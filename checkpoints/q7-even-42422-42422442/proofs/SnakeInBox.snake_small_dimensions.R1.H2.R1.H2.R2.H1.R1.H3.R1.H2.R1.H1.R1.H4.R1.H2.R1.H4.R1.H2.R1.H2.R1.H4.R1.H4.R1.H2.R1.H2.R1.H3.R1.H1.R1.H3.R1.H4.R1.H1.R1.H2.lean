import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35504 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3195139) (lf 1130533258909286422) (lf 548875)) (node (lf 125906229436549) (lf 13087637548) (lf 7674638250666331865110) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 100060793061392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876611) (lf 9371756733043346669614) (lf 876611) (lf 876611))) (node (node (lf 1122438) (lf 3359035) (lf 1062950677531951160) (lf 1122438)) (node (lf 7010555477762724118670) (lf 107214061289518) (lf 8707836088069808390212) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 9298023790048298139676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 7527136373262611120182) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398537) (lf 3178869) (lf 1130537662727225452) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 1144019866924638272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 100067101294636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 1135023662652096590) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5973155863) (lf 138549404860432) (lf 9076689871766028861448) (lf 5973155863)) (node (lf 4094009373) (lf 138554572824700) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 17047617662) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 792718755963994124) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1089541) (lf 3244303) (lf 1130531060825522212) (lf 1089541)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 7969786163542802956324) (lf 8486322024707295297670)) (node (lf 5973352519) (lf 116553870327824) (lf 5973352519) (lf 5973352519)) (node (lf 1990819) (lf 918829986730311726) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3457353) (lf 1098986071620747332) (lf 24740957921293)) (node (lf 106114751783085) (lf 98966985883700) (lf 9002983999846767853648) (lf 106114751783085)) (node (lf 53331750412365) (lf 94568603549726) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 9371909859828724056118) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3441021) (lf 6493893499862860808200) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1144026466477916236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 139649654702126) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 1135039061855010902) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 819740898585133084) (lf 6789041407241773760524) (lf 1302683)) (node (lf 4362592287) (lf 10603446288) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 1080962878158569516) (lf 6241755165) (lf 6241755165)) (node (lf 16443580601) (lf 698140415144149006) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 1044926383417786406) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 819749701120606252) (lf 8707908129171172032550) (lf 90671650296583557193433100)) (node (lf 12101460473105837752328) (lf 9297870667660967264284) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15638241445) (lf 9371954891426951331886) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3490135) (lf 1107994370387132486) (lf 918828891447050372)) (node (lf 16308936883) (lf 878307492667850806) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 7527055295275178770462) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 1144019866924728384) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 810733704834072708) (lf 107212987154448) (lf 7969669054559328321544) (lf 810733704834072708)) (node (lf 516157) (lf 963886881576763476) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 138550679928886) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 747682759421771784) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399822) (lf 1134996726765027356) (lf 8707908114877520871436) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 14362001424) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 9371810775139363586092) (lf 6510338079) (lf 6510338079)) (node (lf 114852565098911132447113276) (lf 1062934733740933134) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 1044931880975925296) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 131952939393068) (lf 8560172056890246201400) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 7527046286976412385308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 7896125296833490157620) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3228003) (lf 1130531064315183192) (lf 96217938911367)) (node (lf 103916265447573) (lf 107215269249088) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 7896125284738862252062) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192090799) (lf 1135019264605536332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 107215269134352) (lf 7305739390291907379208) (lf 118208171532435)) (node (lf 1564827) (lf 131955758227542) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 15033172046) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 1044920334828765192) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033958556) (lf 878307491057238046) (lf 8559964871516177481748) (lf 15033958556)) (node (lf 581699) (lf 864786790262095888) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 9298113870836938735660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089185) (lf 1130531059751780372) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 747687708499165220) (lf 1204357)) (node (lf 8412526040113556504708) (lf 12080930868) (lf 7969822184643240591382) (lf 8412526040113556504708)) (node (lf 5839118407) (lf 1144014369366392848) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 7896026214343152943150) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3375425) (lf 1130512371275055172) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 131953072652323) (lf 9003074065242245660740) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 9298077833243826683932) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742795) (lf 1080969475899523126) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750792) (lf 3162487) (lf 1130537662861443182) (lf 10035389090457605750792)) (node (lf 93696104730989123407757334) (lf 954875276826345539) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 117659287601196) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 1135024762163740750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155849) (lf 139646432993296) (lf 9076734907762302648328) (lf 5973155849)) (node (lf 12953559213) (lf 1144052854756982908) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 7084333445201925619756) (lf 2056395) (lf 2056395)) (node (lf 2023669) (lf 1130512367516958732) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 1130537657895387172) (lf 2483134469)) (node (lf 11745468587) (lf 1966243) (lf 7969930278730879074340) (lf 11745468587)) (node (lf 5973270537) (lf 139646433083408) (lf 5973270537) (lf 5973270537)) (node (lf 7852597349) (lf 9298077843139431333934) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 936857584546742342) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 1008905283517022260) (lf 9076861048134287851600) (lf 105564995961004)) (node (lf 53331750412305) (lf 105563719991326) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 9372080996614564446262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465171) (lf 3359103) (lf 9002650693891923230728) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 116561319460942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 116560312827956) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1144052859924365436) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 918823944650850332) (lf 7969732107153134878732) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 86866653331472) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 7527091331768779194412) (lf 16980386013) (lf 16980386013)) (node (lf 15638143161) (lf 792718756098211854) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 1071947981182058534) (lf 1543577607)) (node (lf 130303739125925) (lf 918828887084204067) (lf 7969822198936891752496) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 98966515908636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 7084369478396991160372) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3440987) (lf 1130522267685158992) (lf 17043571204107)) (node (lf 1482805) (lf 963870386754863158) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 9297942726354516951070) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298226494919463764140) (lf 8265105220901695832128) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248516) (lf 94562496643088) (lf 7674584199774221926408) (lf 954862087519248516)) (node (lf 516147) (lf 131955623100451) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 116561118134336) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 828747552714588168) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095695) (lf 1144000075715338268) (lf 7674593210272011567118) (lf 12819095695)) (node (lf 11806208975238779568176) (lf 17046683664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604047) (lf 8265060173910305767468) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 738675560972320788) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3506477) (lf 1071953478740197424) (lf 13355901063)) (node (lf 61026184060943) (lf 1144008871808172067) (lf 8560226100085774745656) (lf 61026184060943)) (node (lf 130305886871749) (lf 7895990175650529263644) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577798375) (lf 131953475567668) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988618) (lf 3178857) (lf 1130534362850115672) (lf 95668115988618)) (node (lf 134702322458773) (lf 963877535526600768) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 963857187447881758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 1080980472492359756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 5235040272) (lf 9076626821371245559816) (lf 118209782210711)) (node (lf 2056371) (lf 1144031961552699459) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 117661971955796) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 1071941932593037320) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 417827) (lf 954852741804097566) (lf 7674674278363839266836) (lf 417827)) (node (lf 1630403) (lf 131953072652304) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 9298167914032467279916) (lf 15101321425) (lf 15101321425)) (node (lf 17114603713) (lf 1130537656821645332) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1130504672546062372) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 13087719478) (lf 7969930271034297679894) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 131954280759312) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925351) (lf 7527136368864564609070) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 972885282054144068) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1144009973803499566) (lf 8707800060372300988486) (lf 26941189365777)) (node (lf 43435743043599) (lf 1144000075715428380) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 7896125297933001785398) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3277175) (lf 5239505895649074839560) (lf 5570207763)) (node (lf 101717107859607) (lf 1008918473160097859) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 139649520484396) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175177937) (lf 139654083887182) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261056277933637640) (lf 10940022812) (lf 9002983960264349253640) (lf 1261056277933637640)) (node (lf 16980091061) (lf 774704900767711248) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 7895990184446622285868) (lf 6510321749) (lf 6510321749)) (node (lf 2023609) (lf 1044920335097200652) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 1130504672680280102) (lf 9463472261)) (node (lf 15772016811) (lf 16913031292) (lf 9076734923155465437220) (lf 15772016811)) (node (lf 5436383241) (lf 131956428505104) (lf 5436383241) (lf 5436383241)) (node (lf 7315693637) (lf 1144009971320078382) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3457359) (lf 1130522267014070342) (lf 112710479093899)) (node (lf 131954281685164) (lf 131953475477556) (lf 9076861052532334362712) (lf 131954281685164)) (node (lf 6510223377) (lf 16107421726) (lf 6510223377) (lf 6510223377)) (node (lf 132507057823917) (lf 8265060184905422045248) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 3473791) (lf 6789068426640514777096) (lf 46732801187861)) (node (lf 3825655861) (lf 16106766403) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 138550545711156) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415253) (lf 698136016694919176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345237) (lf 107212853329948) (lf 7969786150348663422988) (lf 14832345237)) (node (lf 12953575607) (lf 11543085072) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 9297978762848117375020) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 891797947900542990) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 882802294390292528) (lf 4764852231)) (node (lf 130304007577741) (lf 107213927071788) (lf 7969930285327948841008) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 116558702215196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892455) (lf 9297978767246163886132) (lf 1892455) (lf 1892455))) (node (node (lf 43431850270727) (lf 3408225) (lf 1130533262801600592) (lf 43431850270727)) (node (lf 64324987297813) (lf 131954483052598) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 7084369466302363254814) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 9298167925027583557696) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838659603) (lf 95662008287248) (lf 7969741112153366380552) (lf 5838659603)) (node (lf 94905178124558540946620442) (lf 1135023665269669972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 729173) (lf 138551351017536) (lf 729173) (lf 729173)) (node (lf 16443547861) (lf 891797947497889800) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100797085) (lf 774708756708950046) (lf 7674674275065304383502) (lf 15100797085)) (node (lf 1441187619047669808) (lf 864785690750451728) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101321375) (lf 954857684640317484) (lf 15101321375) (lf 15101321375)) (node (lf 115457101795695841518534718) (lf 882786895388696596) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1140924423) (lf 3211569) (lf 882806692436803640) (lf 1140924423)) (node (lf 97318524510375) (lf 810743601377476654) (lf 7674737355146901635140) (lf 97318524510375)) (node (lf 130306155323589) (lf 7527082315773431414812) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 9298113875234985246772) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 3342697) (lf 1130533264412213352) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 131954281570368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 1080980469405351966) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788374702) (lf 9298122895628379537484) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419851410) (lf 116561319460880) (lf 8560172030501967134728) (lf 963870386419851410)) (node (lf 9224227824150015983770) (lf 1135030262339436640) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 123159664394326) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 1107970729612066824) (lf 16577880279) (lf 16577880279))) (node (node (lf 1466531) (lf 131951998820382) (lf 7969930269934786052116) (lf 1466531)) (node (lf 5704884293) (lf 864790088797028368) (lf 5704884293) (lf 5704884293)) (node (lf 1843421) (lf 9372080991117006307372) (lf 1843421) (lf 1843421)) (node (lf 16980517057) (lf 882790749182656534) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 1130512369127571492) (lf 1335435)) (node (lf 819750800901554310) (lf 13087801408) (lf 8707908120375079010326) (lf 819750800901554310)) (node (lf 5436399685) (lf 954875276826345488) (lf 5436399685) (lf 5436399685)) (node (lf 1990891) (lf 8265006131814288850990) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3293509) (lf 1062957274601717828) (lf 42333143932939)) (node (lf 1369121227842879504) (lf 864790088998453300) (lf 9076861042636729712710) (lf 1369121227842879504)) (node (lf 100949364644900102929465358) (lf 9371900838335818137628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 131953609785398) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 3219847) (lf 7969624018563054534664) (lf 14161191059)) (node (lf 135801968418967) (lf 131955086164035) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 117659421818926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175145137) (lf 1144046260975550548) (lf 16175145137) (lf 16175145137))) (node (node (lf 253979) (lf 783715955829489692) (lf 9003074032256896827400) (lf 253979)) (node (lf 9298023808193998979228) (lf 1008892084880637968) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820749) (lf 7084360466799689891884) (lf 6241820749) (lf 6241820749)) (node (lf 2007273) (lf 1071941932861472780) (lf 2007273) (lf 2007273)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 1130512369261789222) (lf 10000375941)) (node (lf 26941055082509) (lf 783720904101576748) (lf 8707745999584586399782) (lf 26941055082509)) (node (lf 7047159889) (lf 1144052852273938448) (lf 7047159889) (lf 7047159889)) (node (lf 6778560549) (lf 9371900848231422787630) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3424597) (lf 1130533262130511942) (lf 112711552835717)) (node (lf 3691405331) (lf 1144013272338382900) (lf 3691405331) (lf 3691405331)) (node (lf 16107839692) (lf 7527046288075924013086) (lf 16107839692) (lf 16107839692)) (node (lf 139104127590605) (lf 954868679756595264) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626117) (lf 85766403489808) (lf 8707529810309797806088) (lf 99516339626117)) (node (lf 12416639157) (lf 139648916504654) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 12214452278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 698140414741495816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 1008892084880957468) (lf 7969930265536739541004) (lf 1302559)) (node (lf 12819292335) (lf 12885426192) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 7822284272944942678060) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1130517865209397262) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 936845489918836784) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 1008900880973791267) (lf 9002947953457562779696) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 138548935098396) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274535) (lf 1080969475765305396) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3514795) (lf 1130537660848177232) (lf 43433863667727)) (node (lf 101716973740181) (lf 1144014369366499382) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 7527136360068471586846) (lf 64327135158341) (lf 64327135158341)) (node (lf 61029808201775) (lf 9372081002112122585152) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5838921751) (lf 98960543219728) (lf 7674638242969750470664) (lf 5838921751)) (node (lf 1548443) (lf 1144030864524427348) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 16107798604) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 972852292208517128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15033680028) (lf 810734798842003486) (lf 9076770939857856561166) (lf 15033680028)) (node (lf 12953526449) (lf 1135001672419213328) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1135001672419491884) (lf 1843297) (lf 1843297)) (node (lf 17114833137) (lf 936833944576983060) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 139273) (lf 3391797) (lf 1130517868027969592) (lf 139273)) (node (lf 105015240155279) (lf 878307492130979886) (lf 7969930296323065118788) (lf 105015240155279)) (node (lf 121509793800333) (lf 9297978754052024352796) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 9298167918430513791028) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 3211631) (lf 1130537662458789992) (lf 44533509398543)) (node (lf 31339772698647) (lf 1135012667535679552) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 1144046257351671838) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194349) (lf 1135039061183922252) (lf 16175194349) (lf 16175194349))) (node (node (lf 3825393685) (lf 123158389325840) (lf 7969885227341442498568) (lf 3825393685)) (node (lf 8389140541) (lf 1144037459110920259) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 16107962464) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 698140415009931276) (lf 17114783927) (lf 17114783927))) (node (node (lf 10773348927598900822020) (lf 1134993975838007326) (lf 8707908119275567382548) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 1135006070465789968) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843409) (lf 810743595673223214) (lf 1843409) (lf 1843409)) (node (lf 16175079617) (lf 1130522263792844822) (lf 16175079617) (lf 16175079617)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1071941933532561430) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 11678277678) (lf 9076590800270807924758) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 954863182198259728) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942147) (lf 7084369475098456277038) (lf 942147) (lf 942147))) (node (node (lf 1122436) (lf 3391803) (lf 1130537659237564472) (lf 1122436)) (node (lf 8781505959783715651750) (lf 954858789453594670) (lf 9076770969544670511172) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 9371810766343270563868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 864791189248278582) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035244958226898321416) (lf 3195253) (lf 1108015261108060268) (lf 10035244958226898321416)) (node (lf 93696104730989123407855654) (lf 1144021520621748288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 105564659515436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 1144030862041055310) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825377289) (lf 138546787147792) (lf 7969930263337716285448) (lf 3825377289)) (node (lf 8389107757) (lf 139654083887139) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 139654889193596) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 1130500272888872972) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 872488965) (lf 3293455) (lf 1062939682415673380) (lf 872488965)) (node (lf 1400875) (lf 15033720928) (lf 7674674287159932289060) (lf 1400875)) (node (lf 7047094343) (lf 117653516173328) (lf 7047094343) (lf 7047094343)) (node (lf 8929278100447367282850) (lf 7822338317239982850094) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3162443) (lf 1130537660042870852) (lf 42333143965709)) (node (lf 132503030849709) (lf 954862087988478004) (lf 9076770976141740277840) (lf 132503030849709)) (node (lf 44535523155985) (lf 95668115193886) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429720636300764741676) (lf 9298167919530025418806) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1946329107) (lf 3473789) (lf 6789041405042750504968) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 1144026463994478659) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 100067638165556) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896979) (lf 1144046261109768278) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269907) (lf 864780749122306076) (lf 7674485122781442850828) (lf 1269907)) (node (lf 8523358271) (lf 774706000279355408) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 9297969755648862617644) (lf 8389369885) (lf 8389369885)) (node (lf 1908953) (lf 738675560569667598) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 1130531060959739942) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 864785690750451747) (lf 7231952435987167510576) (lf 90673421238059478307651620)) (node (lf 12101532535098593296392) (lf 9371657643955939688476) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16443613413) (lf 1135039059170656302) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707914) (lf 3539287) (lf 1130538759688732742) (lf 918828892453707914)) (node (lf 12282388627) (lf 918834390481076278) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 783713201815928862) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 1080980471687053376) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954848892909928580) (lf 1335312) (lf 8559964864919107715080) (lf 954848892909928580)) (node (lf 499755) (lf 1008922875703066708) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 139650191573046) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662549) (lf 1130494775062216712) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546511) (lf 1134992876326379548) (lf 6124994650483552600078) (lf 10671546511)) (node (lf 17114325151) (lf 15033171984) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 918828887218683948) (lf 6376054863) (lf 6376054863)) (node (lf 16980549869) (lf 1071941932995690510) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 1130531061630828592) (lf 11208351879)) (node (lf 1433647) (lf 131952938606636) (lf 7969885253729721565240) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1080958479038251036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798631) (lf 1080976072835170356) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 3260771) (lf 1062968269717995608) (lf 783713206178758790)) (node (lf 101716973625493) (lf 954868685058244672) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1080976071358775326) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 1144026463994495052) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 112163272884240) (lf 7674674271766769500168) (lf 118209782145171)) (node (lf 2056383) (lf 1135024764781297750) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1966158) (lf 761931) (lf 761931)) (node (lf 69826975260727) (lf 1130531058946473992) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 303139) (lf 918823944785068062) (lf 7674584206371291693076) (lf 303139)) (node (lf 614467) (lf 918829986595848208) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 9371900847131911159852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089153) (lf 1062934734143586324) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1130494776941264932) (lf 1335429)) (node (lf 1368103) (lf 12080144436) (lf 9076626829067826954262) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 918839882200645648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990885) (lf 1080963977804431406) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3408193) (lf 936856485035114564) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 131953073610798) (lf 9076861041537218084932) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 9371864809538799108124) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 9298023804341949300790) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605734408) (lf 3211639) (lf 1108016360619688046) (lf 10035389090457605734408)) (node (lf 101717107957927) (lf 954875284275494988) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 123156845821996) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 1144031961552699470) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261038683465875464) (lf 139651063988240) (lf 8560262102494514708488) (lf 1261038683465875464)) (node (lf 12953559197) (lf 1144052852273938499) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 7527055302971760164908) (lf 1663131) (lf 1663131)) (node (lf 16577896665) (lf 936833944040112140) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4630618117) (lf 3490065) (lf 1130538757407031332) (lf 4630618117)) (node (lf 11611234443) (lf 1966147) (lf 8560226089090658467876) (lf 11611234443)) (node (lf 7047012361) (lf 131955623100432) (lf 7047012361) (lf 7047012361)) (node (lf 7047258181) (lf 9371864819434403758126) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 1130517868967493702) (lf 81000833945388945089052676)) (node (lf 131953275027628) (lf 1008905279020490804) (lf 8707908156658962727000) (lf 131953275027628)) (node (lf 6510223437) (lf 112160789856286) (lf 6510223437) (lf 6510223437)) (node (lf 139104127639725) (lf 918839882334961728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 3383707) (lf 9076437670186895654920) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 123156241842254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 117659824472116) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 85221278965768) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606868) (lf 918841536836894748) (lf 6789149493632830849036) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 131951998779408) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 7896026213243641315372) (lf 15101304989) (lf 15101304989)) (node (lf 1108019664322756792) (lf 828747553117241358) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 1130534359494672422) (lf 2617319431)) (node (lf 97318390243469) (lf 918828892922937388) (lf 8560118009296671146032) (lf 97318390243469)) (node (lf 15772262603) (lf 100066027552796) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 7527091336166825705524) (lf 16443547813) (lf 16443547813))) (node (node (lf 43431850270731) (lf 3539291) (lf 1044949473161969744) (lf 43431850270731)) (node (lf 31339638464533) (lf 1008906383028650038) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 7527082316872943042590) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 1080981571198697536) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1237015) (lf 107213926793232) (lf 7969732104954111623176) (lf 1237015)) (node (lf 516139) (lf 131955623747668) (lf 516139) (lf 516139)) (node (lf 729175) (lf 117660629778496) (lf 729175) (lf 729175)) (node (lf 16980549861) (lf 1130504670667014152) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966579343) (lf 1144021518205829148) (lf 6789194530728616263694) (lf 14966579343)) (node (lf 11806208975238779568176) (lf 783720896249823248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6375989279) (lf 1080976072298299436) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544902529118) (lf 1130493676355878932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 1098975076504469552) (lf 13356032135)) (node (lf 61026049777679) (lf 1144008874291871788) (lf 9076734934150581715000) (lf 61026049777679)) (node (lf 112713566560397) (lf 1080959578549895196) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 1135006070466002996) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988614) (lf 3211625) (lf 1130537661385048152) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 1008911880586788928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 131951999172638) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262788374758) (lf 9298113888429124780108) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782145159) (lf 13086867472) (lf 7305793433487435923464) (lf 118209782145159)) (node (lf 1400987) (lf 131956429054048) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 123159530176596) (lf 778315) (lf 778315)) (node (lf 13798732086116386258998) (lf 1130534357481406472) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1351843) (lf 963859941058854942) (lf 7969822183543728963604) (lf 1351843)) (node (lf 1663171) (lf 1135002771930857488) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 9371954890327439704108) (lf 1843423) (lf 1843423)) (node (lf 2072817) (lf 792718756635082774) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 882795697320525860) (lf 1335431)) (node (lf 100617059360903) (lf 12885426211) (lf 8560262110191096102934) (lf 100617059360903)) (node (lf 126457193447558) (lf 1135012667535654928) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990887) (lf 864786791201767470) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3522881) (lf 1130522266879852612) (lf 1155085)) (node (lf 35737416622097) (lf 1144009971319988270) (lf 8560262136579375169606) (lf 35737416622097)) (node (lf 61028197523471) (lf 8265096193911231774748) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1080976072969388086) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 3342711) (lf 6493884492663606050824) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 1008918479804039244) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 98967723868206) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177905) (lf 1144052852273938510) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261056277933621256) (lf 13087506460) (lf 9076770936559321677832) (lf 1261056277933621256)) (node (lf 12684992669) (lf 783712100156669968) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1080959579623637036) (lf 6510321741) (lf 6510321741)) (node (lf 16577798361) (lf 1130531059214909452) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 882796796832153638) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 17046986878) (lf 8707836070477622345764) (lf 8633859947400709554314)) (node (lf 7047159877) (lf 1135030259721961488) (lf 7047159877) (lf 7047159877)) (node (lf 7315693605) (lf 7896161322331974303790) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835723) (lf 3277139) (lf 1044943975603830854) (lf 112711552835723)) (node (lf 1466419) (lf 131954483036212) (lf 9076870059731589120088) (lf 1466419)) (node (lf 132506252353741) (lf 138549069316126) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091597) (lf 1080976073640476736) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626131) (lf 3506559) (lf 7674512142180183867400) (lf 99516339626131)) (node (lf 4362543159) (lf 16107724878) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 139650057355316) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1130481580922486792) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12684861581) (lf 954852741669879836) (lf 7674674273965792755724) (lf 12684861581)) (node (lf 12953575599) (lf 11677319184) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 9371765739143089799212) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 1130512367651176462) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 1130511270421233712) (lf 2617434119)) (node (lf 130304812884133) (lf 954857684640227372) (lf 8560226095687728234544) (lf 130304812884133)) (node (lf 1679437) (lf 117658213859356) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 9371765743541136310324) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 3440993) (lf 1071971070926241872) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 1135007172595253302) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1080963976730689566) (lf 14430134419) (lf 14430134419)) (node (lf 61030076637231) (lf 9371954901322555981888) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 2080563207) (lf 107214061027344) (lf 8707610875103090622472) (lf 2080563207)) (node (lf 1564861) (lf 1135023662652096579) (lf 1564861) (lf 1564861)) (node (lf 794713) (lf 139650862661696) (lf 794713) (lf 794713)) (node (lf 16443547829) (lf 1130512367248523272) (lf 16443547829) (lf 16443547829))) (node (node (lf 15101075615) (lf 878296495940796446) (lf 8707745986390446866446) (lf 15101075615)) (node (lf 1441187618913452080) (lf 918828887084204048) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 17114587351) (lf 963864884029276204) (lf 17114587351) (lf 17114587351)) (node (lf 17114783983) (lf 882790749048438804) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 73735) (lf 3244337) (lf 1130511270958104632) (lf 73735)) (node (lf 105015240155303) (lf 819750793317302307) (lf 7969885260326791331908) (lf 105015240155303)) (node (lf 114912724033677) (lf 7822230220953321111580) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 9371900851529957670964) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3178861) (lf 1071984265065775208) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 131954280783936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 9298113863140357341214) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788341934) (lf 9371909871923351961676) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 963870385950048390) (lf 117658683621392) (lf 8707745983091911983112) (lf 963870385950048390)) (node (lf 4362575925) (lf 1135030259721961539) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 16107880534) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 1130538755527983112) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351717) (lf 131952335372318) (lf 8560262109091584475156) (lf 1351717)) (node (lf 55531042086981) (lf 98961281417232) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 6715425586424339398702) (lf 15101272273) (lf 15101272273)) (node (lf 1974497) (lf 1130511268676403222) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 972867689868099620) (lf 1335443)) (node (lf 1035927981531652258) (lf 13691543628) (lf 9076861016248450646038) (lf 1035927981531652258)) (node (lf 5973270597) (lf 131955086163984) (lf 5973270597) (lf 5973270597)) (node (lf 1925315) (lf 1080969475362652206) (lf 1925315) (lf 1925315))) (node (node (lf 15944059559941) (lf 3211591) (lf 1130533261996294212) (lf 15944059559941)) (node (lf 11215908654132681342992) (lf 918833285130780707) (lf 8560262142076933308496) (lf 11215908654132681342992)) (node (lf 100949364644900102929432590) (lf 1135039057962696732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478765) (lf 1135007169977630774) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 3375485) (lf 9076428662987640897544) (lf 12013723795)) (node (lf 105015642742935) (lf 131955087138892) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 123156980039726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132506789224625) (lf 9372081013107238862932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 221203) (lf 810737553593761820) (lf 9076861008551869251592) (lf 221203)) (node (lf 1564735) (lf 131951864545296) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 7527082324569524437036) (lf 8389369941) (lf 8389369941)) (node (lf 2007257) (lf 1098963530625744908) (lf 2007257) (lf 2007257)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 936839992360697894) (lf 11074117765)) (node (lf 59926672416805) (lf 783720897659125804) (lf 7969930279830390702118) (lf 59926672416805)) (node (lf 5973352457) (lf 86871887822876) (lf 5973352457) (lf 5973352457)) (node (lf 15906709733) (lf 1080981569990737966) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 3359063) (lf 1071965573368102982) (lf 112711552966797)) (node (lf 92487031301390908245950482) (lf 1144013269854871604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131956429430988) (lf 7895981169550786134046) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590573) (lf 1008911876090347584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 107212852920336) (lf 9076464691784659927048) (lf 117108525670533)) (node (lf 12953526455) (lf 139646433083459) (lf 12953526455) (lf 12953526455)) (node (lf 9076770979996205891734) (lf 116560447045686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798484) (lf 1130485978969063432) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551816850382935736334) (lf 131952335355932) (lf 8560226075896518934540) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 13690830864) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 8265006130714777223212) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347516) (lf 972862741193359374) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 1130517867491098672) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 1008900885470511148) (lf 9076734929752535203888) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 139648446742556) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986864231) (lf 9371810779537410097204) (lf 7986864231) (lf 7986864231))) (node (node (lf 81604190059559036492267526) (lf 3539297) (lf 1107999867945271376) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 918841539252813888) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 1080969474288910366) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438094895) (lf 954875276826361932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650327059) (lf 100066497314832) (lf 7969786148149640167432) (lf 30238650327059)) (node (lf 2056381) (lf 1144030862041055299) (lf 2056381) (lf 2056381)) (node (lf 15101272277) (lf 138552156323916) (lf 15101272277) (lf 15101272277)) (node (lf 139104664330421) (lf 972862740790706184) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123158188507292) (lf 819744752982736926) (lf 6789077440436839301140) (lf 123158188507292)) (node (lf 1581241) (lf 1144008871808172048) (lf 1581241) (lf 1581241)) (node (lf 12986944728738600517712) (lf 1144008871808450604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833121) (lf 972862741596012564) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 9195012228) (lf 3424565) (lf 972878684984377400) (lf 9195012228)) (node (lf 131403384971431) (lf 918829992434565166) (lf 8560226106682844512324) (lf 131403384971431)) (node (lf 130305886822541) (lf 7527136358968959959068) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 1135039059573309492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 3244399) (lf 1108013062084804712) (lf 26939175837705)) (node (lf 65424767508519) (lf 1135014321366990912) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 9372080983420424912926) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 1144046260438679628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972877333) (lf 16106414096) (lf 8560181037701221892104) (lf 5972877333)) (node (lf 4094074925) (lf 1144037463741677664) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 138553498501216) (lf 1827027) (lf 1827027)) (node (lf 16577781975) (lf 738675560435449868) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414894044026257412) (lf 1144003926154002462) (lf 9076861015148939018260) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 1144013269854748688) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 7822230230848925761582) (lf 827459) (lf 827459)) (node (lf 1144052859925168320) (lf 1044920335768289302) (lf 1144052859925168320) (lf 1144052859925168320)))))) (node (node (node (node (node (lf 1106053) (lf 3227907) (lf 1130534358420930582) (lf 1106053)) (node (lf 1026915284114751620) (lf 11677491246) (lf 7305739397988488773654) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 131953609588752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 7527091332868290822190) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3522875) (lf 891820483057057819) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 963865988708352046) (lf 8707908145663846449220) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 7822338307344378200092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957033582820) (lf 7822284278442500816950) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389073414974177288) (lf 3228021) (lf 1130538762238869612) (lf 10035389073414974177288)) (node (lf 93696104730989123407855638) (lf 112163272900684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 112161729380396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194321) (lf 1008923970718318670) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972860937) (lf 138551552344080) (lf 8560226073697495678984) (lf 5972860937)) (node (lf 8389107741) (lf 139654084190334) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 6641611587432091074604) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 882790748511567884) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 1130533259848810532) (lf 2483101701)) (node (lf 3154485291) (lf 15033172035) (lf 7674728330355460833316) (lf 3154485291)) (node (lf 5436399625) (lf 16106766352) (lf 5436399625) (lf 5436399625)) (node (lf 1876069) (lf 7896125293534955274286) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3244363) (lf 1107993270875504708) (lf 42334217707533)) (node (lf 132504104607919) (lf 954870335466537012) (lf 8707908152260916215888) (lf 132504104607919)) (node (lf 6510223439) (lf 98966650126366) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873101) (lf 1135039059707527222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3556941843) (lf 3506557) (lf 7674485120582419595272) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 116553870327843) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 105565196386356) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 9372081014206750490710) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 864776894858919964) (lf 7969633027961332547596) (lf 1269899)) (node (lf 4228309039) (lf 810734797835190288) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 9371756731943835041836) (lf 15101305045) (lf 15101305045)) (node (lf 1908921) (lf 747682759824424974) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1105927) (lf 3440927) (lf 1062940781927301158) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 864785697394393132) (lf 7305739412282139934768) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 94568469331996) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1144046258425413678) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707908) (lf 3359067) (lf 972891874627551259) (lf 918828892453707908)) (node (lf 16308953267) (lf 100066497511478) (lf 16308953267) (lf 16308953267)) (node (lf 5704933395) (lf 7895990176750040891422) (lf 5704933395) (lf 5704933395)) (node (lf 8855504637150434525356) (lf 9298113881832055013440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248530) (lf 1597456) (lf 8707538817509052563464) (lf 954862087519248530)) (node (lf 499739) (lf 1008922871206674499) (lf 499739) (lf 499739)) (node (lf 5973401685) (lf 112163071557696) (lf 5973401685) (lf 5973401685)) (node (lf 16443662517) (lf 792718755695558664) (lf 16443662517) (lf 16443662517))) (node (node (lf 12819095703) (lf 1135014318951071772) (lf 7674584203072756809742) (lf 12819095703)) (node (lf 1581121) (lf 1966096) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 7822338316140471222316) (lf 8523604055) (lf 8523604055)) (node (lf 16980484317) (lf 1130534357884059662) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 1062946279485440048) (lf 13355835527)) (node (lf 26941189316623) (lf 131954482970668) (lf 9076689898154307928120) (lf 26941189316623)) (node (lf 114912724082885) (lf 9371720694350722990108) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 9298077846437966217268) (lf 6912794663) (lf 6912794663))) (node (node (lf 86871016292486) (lf 3309923) (lf 1130533263338471512) (lf 86871016292486)) (node (lf 134702591025317) (lf 954870336271843392) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 9298077834343338311710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 7896161338824648720460) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 5234778128) (lf 7969822176946659196936) (lf 100615985488007)) (node (lf 1466539) (lf 1135024762163740739) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 16912449614) (lf 1007709) (lf 1007709)) (node (lf 69826975162455) (lf 1062934733338279944) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 319523) (lf 89620801503262) (lf 6789194534027151147028) (lf 319523)) (node (lf 680003) (lf 95662746484752) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 8265105209906579554348) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114734817) (lf 1071941933398343700) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 792723704772952100) (lf 1597573)) (node (lf 10847144907794593103878) (lf 13087703092) (lf 8707745990788493377558) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 105558351282192) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876163) (lf 9297978763947629002798) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3440961) (lf 1130517868833275972) (lf 11476787339)) (node (lf 1450033) (lf 131954482987054) (lf 7969930297422576746566) (lf 1450033)) (node (lf 61028331806735) (lf 131951864954908) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 918834384776822838) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3228023) (lf 1130538762373087342) (lf 1543675923)) (node (lf 101717107957911) (lf 963882476215304227) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 16107536428) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 1135030259721961550) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056275651919880) (lf 711654507528044572) (lf 8707836055084459556872) (lf 1261056275651919880)) (node (lf 12685058221) (lf 1144052856904466556) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 783720898397323308) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023657) (lf 972862741059141644) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 792724804284579878) (lf 2483200005)) (node (lf 15772000427) (lf 1966275) (lf 8781587017975575740452) (lf 15772000427)) (node (lf 5973352517) (lf 1135023662652096528) (lf 5973352517) (lf 5973352517)) (node (lf 7047258149) (lf 131953072914478) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 972886377069330459) (lf 81000834017446539126980612)) (node (lf 1080969475564880044) (lf 1008913530995081268) (lf 8781713147352444665944) (lf 1080969475564880044)) (node (lf 5436448785) (lf 117658348077086) (lf 5436448785) (lf 5436448785)) (node (lf 130307900154029) (lf 7822338327135587500096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704491029) (lf 3408255) (lf 5534689829625983565832) (lf 5704491029)) (node (lf 1515577) (lf 123158389325902) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 123157382692916) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 698134917183275016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606860) (lf 89620667285532) (lf 6789194529629104635916) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 1134993975837704208) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 8264961094718503436332) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 1130504671069667342) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 1130537658029604902) (lf 4764803079)) (node (lf 130304007577765) (lf 918841537910636588) (lf 7674728336952530599984) (lf 130304007577765)) (node (lf 13758980235) (lf 105563585773596) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 819754093462863924) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204103) (lf 3318163) (lf 1130531063778312272) (lf 17043571204103)) (node (lf 64325255864357) (lf 1008913531129298998) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1080962877219045406) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 9298122889031309770816) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 95660598910992) (lf 8707601867903835865096) (lf 2080563219)) (node (lf 516123) (lf 131955623100483) (lf 516123) (lf 516123)) (node (lf 6510288981) (lf 123158187999296) (lf 6510288981) (lf 6510288981)) (node (lf 16980549845) (lf 882790748243132424) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140077751713934) (lf 10940039198) (lf 7674638246268285353998) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 810742494416699408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 9298077842039919706156) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 792718756500865044) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 1130537658700693552) (lf 7305658333200028598407)) (node (lf 91276186993368266130636814) (lf 1144008871808360492) (lf 9076770962947600744504) (lf 91276186993368266130636814)) (node (lf 130305886871693) (lf 9297942725255005323292) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257831) (lf 1144013269854961716) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3228009) (lf 1130538760896692312) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1008911876090257472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1144001175227056158) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 9371900864724097204300) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003734659206) (lf 116559171977232) (lf 7674728314962298044424) (lf 819742003734659206)) (node (lf 2056363) (lf 131956428505155) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 16107864148) (lf 680011) (lf 680011)) (node (lf 13798700558169410289718) (lf 1098963530357309448) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1368227) (lf 1008895937332641822) (lf 8707745989688981749780) (lf 1368227)) (node (lf 1728707) (lf 1144009971319816208) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 1135039059036438572) (lf 15101305049) (lf 15101305049)) (node (lf 2072801) (lf 1130504671606538262) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1130511269615927332) (lf 1597575)) (node (lf 127005875364007) (lf 12886237248) (lf 8707836062781040951318) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1144019866924613648) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 7822284274044454305838) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582155) (lf 3547567) (lf 1044942876092203076) (lf 24740152582155)) (node (lf 35737416605713) (lf 819754099167117364) (lf 8707836089169320017990) (lf 35737416605713)) (node (lf 100949364644900102929465414) (lf 1080980469271134236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 9298077847537477845046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3449251) (lf 6789032397843495747592) (lf 10134659219)) (node (lf 100617327796375) (lf 131955086164003) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907527) (lf 100067235512366) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507057660081) (lf 9298167936022699835476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 774708756574732316) (lf 8707908112678497615880) (lf 1269787)) (node (lf 16980091053) (lf 864776894657298448) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 9297942734051098345516) (lf 8389402717) (lf 8389402717)) (node (lf 16577798329) (lf 1062934733606715404) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 1130511269750145062) (lf 11074084997)) (node (lf 1417261) (lf 17047249022) (lf 8707908128071660404772) (lf 1417261)) (node (lf 5973254153) (lf 138554572242960) (lf 5973254153) (lf 5973254153)) (node (lf 7852564549) (lf 1080980470479093806) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3293523) (lf 1130531063107223622) (lf 95118293049477)) (node (lf 3691421747) (lf 1135006073083625524) (lf 9003074085033454960744) (lf 3691421747)) (node (lf 131956429430988) (lf 139648580960286) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091565) (lf 9298077853035035983936) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 3539327) (lf 7969660047360073564168) (lf 117108525670547)) (node (lf 4362543157) (lf 138546787237955) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 105565330604086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329300565) (lf 698139315229851656) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14832345229) (lf 954870333855924252) (lf 7969876222341210996748) (lf 14832345229)) (node (lf 12953575583) (lf 12080021520) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 7527136367765052981292) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 936826793187565582) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 891809493645049904) (lf 4764917767)) (node (lf 130303739076749) (lf 954870334929666092) (lf 8707800048277673082928) (lf 130303739076749)) (node (lf 59928820162629) (lf 123155772080156) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986815079) (lf 7527136372163099492404) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789811215) (lf 3473761) (lf 1130534362313244752) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 1135007169977540662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 9297978755151535980574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438291535) (lf 1135039060378615872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691241495) (lf 98959536447504) (lf 9076545756577952743432) (lf 3691241495)) (node (lf 1548467) (lf 1135023667417153620) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 13690847308) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443416757) (lf 936833943771676680) (lf 16443416757) (lf 16443416757))) (node (node (lf 15101075613) (lf 783715955963707422) (lf 7969930266636251168782) (lf 15101075613)) (node (lf 12953575601) (lf 94563234840592) (lf 12953575601) (lf 12953575601)) (node (lf 14967038111) (lf 1008900880974069804) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 891797948303196180) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1140924421) (lf 3309873) (lf 1130512370469748792) (lf 1140924421)) (node (lf 97318524477583) (lf 819750800632234030) (lf 8560181070686570725444) (lf 97318524477583)) (node (lf 130306155323533) (lf 1080962877084827676) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781959) (lf 9298122882434240004148) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854089) (lf 3195245) (lf 1130534363923857512) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 131954483134528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 9371900839435329765406) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144045712696983726) (lf 9298167931624653324364) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851398) (lf 123156241842192) (lf 9076680864566774104072) (lf 963870386419851398)) (node (lf 4362575917) (lf 1135030264486920288) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 138552827412566) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 698136016963354636) (lf 17114783975) (lf 17114783975))) (node (node (lf 10773348927599370608674) (lf 131951999082526) (lf 8707836061681529323540) (lf 10773348927599370608674)) (node (lf 46734412128261) (lf 954862082686615568) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 7084360467899201519662) (lf 15101272273) (lf 15101272273)) (node (lf 1974465) (lf 936833944711200790) (lf 1974465) (lf 1974465))))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1130522264732368932) (lf 1597587)) (node (lf 1035923583015338118) (lf 13691805772) (lf 7674593222366639472676) (lf 1035923583015338118)) (node (lf 7047012421) (lf 1135019264605519888) (lf 7047012421) (lf 7047012421)) (node (lf 1925283) (lf 9298023799943902789678) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582149) (lf 3227975) (lf 1071964473856475204) (lf 24740152582149)) (node (lf 1369129474381430800) (lf 918833290969448500) (lf 8707836094666878156880) (lf 1369129474381430800)) (node (lf 100949364644899552838074382) (lf 1144046257217454108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429645) (lf 1144014369366589494) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 3391869) (lf 5460875831733246869512) (lf 14161207443)) (node (lf 135802505322663) (lf 1135019267223158860) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 16107552814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16174948529) (lf 1080987070233313366) (lf 16174948529) (lf 16174948529))) (node (node (lf 221195) (lf 810733699330375708) (lf 9076870015751124008968) (lf 221195)) (node (lf 4362592311) (lf 1134992876326060048) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 810742496161595436) (lf 6241820701) (lf 6241820701)) (node (lf 2007225) (lf 1130538755796418572) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 1130517866820010022) (lf 13221601413)) (node (lf 59926672416781) (lf 878297596391964716) (lf 8707836071577133973542) (lf 59926672416781)) (node (lf 7047094281) (lf 7526983236581629083676) (lf 7047094281) (lf 7047094281)) (node (lf 16443580645) (lf 9298122879135705120814) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3408215) (lf 1130534361642156102) (lf 774704907278172292)) (node (lf 12282405043) (lf 864791194952532022) (lf 12282405043) (lf 12282405043)) (node (lf 16107962577) (lf 1080958479172468766) (lf 16107962577) (lf 16107962577)) (node (lf 130307497500845) (lf 131954280874048) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 89620801110032) (lf 6789077433839769534472) (lf 117110136348821)) (node (lf 12953526453) (lf 139651063988302) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061472918) (lf 123157516910646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 738675560167014408) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960965571011592206) (lf 131951864864796) (lf 8707836057283482812428) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 638992) (lf 17114325175) (lf 17114325175)) (node (lf 6510338127) (lf 1080969475228434476) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050675216444) (lf 1130522263255973902) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 972874286937866288) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 1008900880973979692) (lf 8707836077074692112432) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 6641602571436743295004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 918833285265195060) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723237347941498886) (lf 3162467) (lf 1130538760359821392) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 105558351282211) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 918821190637289502) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584176538450182190) (lf 1008918473160114252) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47832447049751) (lf 100060054863888) (lf 9076590792574226530312) (lf 47832447049751)) (node (lf 1564851) (lf 1144030866671910996) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 139651667968076) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298262528114529304756) (lf 972852294557827080) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123158188507292) (lf 819741998096760862) (lf 7674521155976508391444) (lf 123158188507292)) (node (lf 1581233) (lf 810743593928343568) (lf 1581233) (lf 1581233)) (node (lf 12986944728738600517712) (lf 8265096202707324796972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833089) (lf 1130522263658627092) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 9195012228) (lf 3359031) (lf 1130522266074546232) (lf 9195012228)) (node (lf 131403384971407) (lf 918841538044854318) (lf 8707800059272789360708) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 864776895597117468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1144046258828066868) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3285391) (lf 1130538761970434152) (lf 44531361882121)) (node (lf 65424767508503) (lf 1144019866924613667) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 95669054717996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 9372081008709192351820) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825393673) (lf 16107462672) (lf 8707754990291166740488) (lf 3825393673)) (node (lf 4094074909) (lf 138554572562556) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 139653010145376) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 1130493675819008012) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517413499013) (lf 1144001175226966046) (lf 7674584207470803320854) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 864791188308672528) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 942183) (lf 1080962878292787246) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 1130531059885998102) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 1138821) (lf 3293443) (lf 1107970730551590934) (lf 1138821)) (node (lf 1026919682161262724) (lf 13087653934) (lf 7674674279463350894614) (lf 1026919682161262724)) (node (lf 1630279) (lf 1135007169977434128) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 819750794927980590) (lf 1892581) (lf 1892581))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 891820488761327684) (lf 80396297311661228071944203)) (node (lf 8781505959783715651726) (lf 1008901984982138926) (lf 8781713136357328388164) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 1080976071224557596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 8265006136212335362102) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 3277173) (lf 1099009161364930670) (lf 10035389090457605750796)) (node (lf 93696104703966975552176150) (lf 954875276826345507) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 11543363628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194289) (lf 131955757334606) (lf 16175194289) (lf 16175194289))) (node (node (lf 5973155861) (lf 139648916504592) (lf 8707800026287440527368) (lf 5973155861)) (node (lf 12953559221) (lf 139654083887171) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 6715398563727063498796) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 891797947766325260) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1071946881670430756) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 15033983072) (lf 7674737337554715590692) (lf 90068884478223274941366282)) (node (lf 7047159879) (lf 138546787237904) (lf 7047159879) (lf 7047159879)) (node (lf 7315726437) (lf 1080976072432517166) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3391821) (lf 1130538759554515012) (lf 42334217805837)) (node (lf 132504104607917) (lf 963869287243235380) (lf 9076843033735778336848) (lf 132504104607917)) (node (lf 5436465169) (lf 100066161770526) (lf 5436465169) (lf 5436465169)) (node (lf 132507057873069) (lf 1144046258962284598) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704425491) (lf 3539325) (lf 7969633025762309292040) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 116553870327875) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 112162266251316) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 9372081019704308629600) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 878307490923020316) (lf 7674584201973245181964) (lf 1286173)) (node (lf 4228309023) (lf 864777994168942608) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 7084369473998944649260) (lf 15101305037) (lf 15101305037)) (node (lf 1777849) (lf 1130494775464869902) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 1130533259983028262) (lf 1006706695)) (node (lf 95119232770189) (lf 878307491996762156) (lf 7674674293757002055728) (lf 95119232770189)) (node (lf 5302231115) (lf 95667980976156) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 9372080992216517935150) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3391835) (lf 972891879123910736) (lf 1171471)) (node (lf 8929043885775664726162) (lf 954863187500105782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 1080959578684112926) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368015970476) (lf 9371900858127027437632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087049461892) (lf 94568939094032) (lf 9076473698983914684424) (lf 954862087049461892)) (node (lf 1007677) (lf 1008922877850550356) (lf 1007677) (lf 1007677)) (node (lf 6510288983) (lf 12885540928) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 1130500272620437512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966579351) (lf 1144003926019784732) (lf 8781388847497343172622) (lf 14966579351)) (node (lf 35738222010417) (lf 16912449552) (lf 35738222010417) (lf 35738222010417)) (node (lf 6376054815) (lf 7896125292435443646508) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 1130538755930636302) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 1130533260654116912) (lf 11208417415)) (node (lf 61026184060967) (lf 1135001675037114412) (lf 7969930289725995352120) (lf 61026184060967)) (node (lf 130306155323595) (lf 7527055294175667142684) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 9371864822732938641460) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 3342691) (lf 1071975468972752984) (lf 95667109314694)) (node (lf 103915996881045) (lf 963875884313002048) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 9371864810638310735902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485231) (lf 8265096220299510841420) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532423) (lf 10939383824) (lf 8560117987306438590472) (lf 118208171532423)) (node (lf 1466523) (lf 1144031964036055126) (lf 1466523) (lf 1466523)) (node (lf 761883) (lf 17046683726) (lf 761883) (lf 761883)) (node (lf 69826975162423) (lf 1130533257969762312) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 352291) (lf 107212987547678) (lf 7674638249566820237332) (lf 352291)) (node (lf 1614019) (lf 963865983540641808) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 9298122878036193493036) (lf 15101321425) (lf 15101321425)) (node (lf 17114734785) (lf 1098963531162615828) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1130500274499485732) (lf 1138823)) (node (lf 10847144912192639614982) (lf 12215148598) (lf 9076680872263355498518) (lf 10847144912192639614982)) (node (lf 126458200121538) (lf 954868679756480528) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876131) (lf 9371765740242601426990) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3473729) (lf 972885277557686299) (lf 13624270987)) (node (lf 35737416622125) (lf 1135002774548742190) (lf 8560226107782356140102) (lf 35737416622125)) (node (lf 61028197556295) (lf 1134992876326469660) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 7822338321638029361206) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3252619) (lf 1130538762775740532) (lf 3422724115)) (node (lf 105015777091751) (lf 1008918477656555596) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 138550008840236) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 138554572243022) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056277933637652) (lf 10469269532) (lf 8781623031379431981064) (lf 1261056277933637652)) (node (lf 12685058205) (lf 10469212176) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 7822203208151649861676) (lf 1810525) (lf 1810525)) (node (lf 2023641) (lf 1130522263121756172) (lf 2023641) (lf 2023641)))) (node (node (node (lf 4630814725) (lf 3358995) (lf 1130500274633703462) (lf 4630814725)) (node (lf 11745452171) (lf 16912769148) (lf 9002947946860493013028) (lf 11745452171)) (node (lf 7047094341) (lf 1144030862041055248) (lf 7047094341) (lf 7047094341)) (node (lf 7852630117) (lf 1135002771931119662) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3359055) (lf 972886381565771846) (lf 95118293049483)) (node (lf 131954281685166) (lf 131953476263988) (lf 9003074076237361938520) (lf 131954281685166)) (node (lf 53331750395921) (lf 123155906297886) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 7896125303430559924288) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704687637) (lf 3441023) (lf 6493920521460625080328) (lf 5704687637)) (node (lf 35737953558581) (lf 16107462734) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 16107601972) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1130480481410842632) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 85767142006812) (lf 7674638245168773726220) (lf 10537312397)) (node (lf 8523341855) (lf 1144001175226662928) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1080963977670213676) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 882790748645785614) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 1130504673351368752) (lf 2617368583)) (node (lf 130304812916909) (lf 94568939372588) (lf 7674737344151785357360) (lf 130304812916909)) (node (lf 15772246155) (lf 112160655638556) (lf 15772246155) (lf 15772246155)) (node (lf 9003074085041038983332) (lf 1080963978207084596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25839664226311) (lf 3375457) (lf 1062963871671484496) (lf 25839664226311)) (node (lf 64325255864341) (lf 131953610481718) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 9371756724247253647390) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324303) (lf 9371909865326282195008) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691175955) (lf 95668450738192) (lf 9076536749378697986056) (lf 3691175955)) (node (lf 1007679) (lf 131955624009812) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 16107700288) (lf 6510288981) (lf 6510288981)) (node (lf 16980549813) (lf 1130511267736879112) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953313437) (lf 10603749406) (lf 7969786151448175050766) (lf 12953313437)) (node (lf 1441187619047702576) (lf 819749693805658128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321431) (lf 9371864818334892130348) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 1130504671472320532) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3178801) (lf 1130538758212337712) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 810743593928343587) (lf 9076861034940148318264) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 9371729701549977747484) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577847527) (lf 1080980470881746996) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 3260777) (lf 1062977065811017832) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 1008913531800387648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 8265096195010743402526) (lf 134704470319253) (lf 134704470319253)) (node (lf 1080995317913796782) (lf 1080981572004003916) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963857191810515078) (lf 116553870237712) (lf 7969876220142187741192) (lf 963857191810515078)) (node (lf 2056347) (lf 131956429316192) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 138552693194836) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086115580952630) (lf 1130537656016338952) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1400995) (lf 1008893184392585246) (lf 9076689878363098628116) (lf 1400995)) (node (lf 1613893) (lf 819754091852234768) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1144046258291195948) (lf 15101305041) (lf 15101305041)) (node (lf 2072769) (lf 882787994900324374) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 1204363) (lf 3391755) (lf 891802896575283236) (lf 1204363)) (node (lf 127005338427527) (lf 12885450816) (lf 9076770944255903072278) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 112155421147152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 7896071250339426730030) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 3227973) (lf 1130531062973005892) (lf 24740957888523)) (node (lf 1369129474381430828) (lf 864790095440904244) (lf 9076770970644182138950) (lf 1369129474381430828)) (node (lf 100948774286038799349235726) (lf 9298113862040845713436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 9371864823832450269238) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3187075) (lf 7674476113383164837896) (lf 12013707411)) (node (lf 135801968418983) (lf 131955086876748) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 105564793733166) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145169) (lf 1135039061720793172) (lf 16175145169) (lf 16175145169))) (node (node (lf 237595) (lf 878296495806578716) (lf 9076842994153359736840) (lf 237595)) (node (lf 16980091037) (lf 85767141687312) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 9371729710346070769708) (lf 6510321693) (lf 6510321693)) (node (lf 16577667257) (lf 1130533258238197772) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 891803996086911014) (lf 13221568645)) (node (lf 24741897609229) (lf 783720896249823267) (lf 7674638259462424887334) (lf 24741897609229)) (node (lf 7046995977) (lf 139654083887120) (lf 7046995977) (lf 7046995977)) (node (lf 7852564517) (lf 9298113871936450363438) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 3391829) (lf 1062958374113345606) (lf 112710479093893)) (node (lf 3557187603) (lf 1135006070465912884) (lf 9076861061328427384936) (lf 3557187603)) (node (lf 15034097868) (lf 6420241643651337650206) (lf 15034097868) (lf 15034097868)) (node (lf 132507057627309) (lf 9371864829330008408128) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 89620666875920) (lf 8559955857719852957704) (lf 117110136283283)) (node (lf 106115288719541) (lf 138551552344142) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 112162400469046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329300533) (lf 1130484879457419272) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8117414155484147122316) (lf 963856087936163868) (lf 8707745985290935238668) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 12214255632) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 864785691690139692) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 936833944174329870) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 1130512369932877872) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 963864889196724268) (lf 8781587024572645507120) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 16107405340) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274567) (lf 864790089736650804) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863553039) (lf 3490145) (lf 1098992668690514000) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 1144014371850010678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 9371765731446508404766) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 1144046259633373248) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 98966985670672) (lf 6789194527430081380360) (lf 5838725143)) (node (lf 1548459) (lf 1144030862041055267) (lf 1548459) (lf 1548459)) (node (lf 14564384981) (lf 123158993305676) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461525) (lf 1130517864806744072) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12886196380) (lf 810737553727979550) (lf 8707836058382994440206) (lf 12886196380)) (node (lf 1581247) (lf 131952938418192) (lf 1581247) (lf 1581247)) (node (lf 17114587295) (lf 131952938696748) (lf 17114587295) (lf 17114587295)) (node (lf 2089213) (lf 1130512368053829652) (lf 2089213) (lf 2089213)))) (node (node (node (lf 73733) (lf 3277107) (lf 936849887965347896) (lf 73733)) (node (lf 131403519221927) (lf 864786790262095907) (lf 9076689904751377694788) (lf 131403519221927)) (node (lf 130306960629957) (lf 1080963976596471836) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 9371909858729212428340) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3244397) (lf 1099005862830047336) (lf 44531361898505)) (node (lf 1499191) (lf 1135012670153392192) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1135039058096914462) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 9371954907919625748556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675913) (lf 123151745310736) (lf 7674737322161552801800) (lf 1543675913)) (node (lf 4362575901) (lf 1144037461594194016) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 139652339056726) (lf 2056413) (lf 2056413)) (node (lf 17114783959) (lf 698139315498287116) (lf 17114783959) (lf 17114783959))) (node (node (lf 10773348923200854310916) (lf 1134996726899245086) (lf 9076770943156391444500) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 131953475354640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843417) (lf 7527082325669036064814) (lf 1843417) (lf 1843417)) (node (lf 1843393) (lf 972862741730230294) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 1044925283906158628) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1335374) (lf 7674638258362913259556) (lf 1035927981061849222)) (node (lf 4765294601) (lf 1144026463994478608) (lf 4765294601) (lf 4765294601)) (node (lf 1990851) (lf 9371810776238875213870) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626565) (lf 3260743) (lf 1130534361507938372) (lf 42332338626565)) (node (lf 1369129474381414416) (lf 98961281417251) (lf 8781623070961850581072) (lf 1369129474381414416)) (node (lf 1712209) (lf 9372080982320913285148) (lf 1712209) (lf 1712209)) (node (lf 68726792429613) (lf 9371900852629469298742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 5534662808028219293704) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1135019269370642508) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 138550143057966) (lf 119311441748167) (lf 119311441748167)) (node (lf 8892402629997261095088) (lf 9298167937122211463254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1286299) (lf 819744752848519196) (lf 6493893502061884063756) (lf 1286299)) (node (lf 4362592303) (lf 1144000075715018768) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 7822230229749414133804) (lf 8389369933) (lf 8389369933)) (node (lf 16443580633) (lf 698139315632504846) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 1130522264866586662) (lf 11074183301)) (node (lf 59926403915789) (lf 810742501865848876) (lf 9076770953051996094502) (lf 59926403915789)) (node (lf 7047159817) (lf 1080950782456741916) (lf 7047159817) (lf 7047159817)) (node (lf 15638241477) (lf 9371909855430677545006) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 3424599) (lf 1130537660177088582) (lf 918820095354028164)) (node (lf 12148170899) (lf 864791188510081078) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 6641611579735509680158) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127393965) (lf 1135012667535769664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 86865915133968) (lf 7674521149379438624776) (lf 117110136283269)) (node (lf 105565532897460) (lf 963886879429279828) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 16107618358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676543674628493180980) (lf 1130493675550572552) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960982613777399830) (lf 131954482839580) (lf 9076770938758344933388) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 14227767312) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 9298023798844391161900) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 1044920335231418382) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1130522265537675312) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 1008913530458210348) (lf 7674728341350577111096) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 7084324429206577840156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 7822338320538517733428) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3195235) (lf 1044953871208480856) (lf 96217938911371)) (node (lf 134702322573461) (lf 105564055650368) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 7822338308443889827870) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503516619794991923246) (lf 131955086180428) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 105557613084688) (lf 7231952413996934955016) (lf 100615985488019)) (node (lf 1564843) (lf 131955757334595) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 14362001486) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 1130522262853320712) (lf 2023543) (lf 2023543))) (node (node (lf 15033958558) (lf 864777994370547742) (lf 7969669061156398088212) (lf 15033958558)) (node (lf 565315) (lf 819750793317302288) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1080980470344876076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089201) (lf 1044920335634071572) (lf 2089201) (lf 2089201)))) (node (node (node (lf 9195012228) (lf 3424567) (lf 1130531062167699512) (lf 9195012228)) (node (lf 131403384938639) (lf 95668451000366) (lf 8560262135479863541828) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 7822284264148849655836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 197919140266084) (lf 9372080995515052818484) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44533509398541) (lf 3482023) (lf 1071986464089030764) (lf 44533509398541)) (node (lf 65424633159703) (lf 1144019869408149568) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 98967589650476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 131955623100494) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972877321) (lf 16106676240) (lf 9002902895471056437256) (lf 5972877321)) (node (lf 8389107765) (lf 138554572243011) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 16913399932) (lf 2056415) (lf 2056415)) (node (lf 16577650871) (lf 747682759690207244) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229502117) (lf 11544059948) (lf 6789194535126662774806) (lf 125906229502117)) (node (lf 954875284410613892) (lf 918834384642424848) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843843) (lf 9297969756748374245422) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 1062934734277804054) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p35504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d214ec20d053a215e9cd8856a82300c403e540f85f2083a9ffc3e727fd0b6617082d906e14ea60f293a8a81b1a1c351540b835e075aa04c66b2679501e0e180e4a80b185430b801ea807070c9d6540187d218ec9ffc03d08f6100223cc47908d616329fec52b0b190c760d78039017d0c5e18b831d06e14fee37b93eca7cf4f9c91553f9910e244a9fbc91911be181210fc1ed043d24263b68901122e24229f3c7a3245206249f353f582fe48a29f9c3dd03bd4fc60f2804b2753198c9d453ef8d161b12189c313043d4fb634586eea7d71bdc33386eea7c70f9c9f153e98dee1bba9f3c7a524451dbe11883708ed71dbc2fe876aa7cb079433182ff041d4f8e0208402a7c30794332820e902f19b49ae4087902e021a9efc26504194f7613180ec91e323c443053db800a005432484f108054f66002801109e6050a292c06902fa47f2290c5250a4216329c8c267041914f61f493908a7714ec2bd853ca7af01ac99153cd899614e2969c3e725a5469e17f93cc91e3221c478867e8653009401191a6864f0c9c1ae8328a70b078c9c253cd83ca4f329eac0db27a7216c410c90f10414f46004800502d94f3e002816ea79b1964029820e881f0fa420742f580ca104a178c2f506aa0bc2984c06b26114f2e293840e82eb0de41b983751b4505c60ba801102e11b2e1d085c126e51b1e36586090d8d4f263d6859f014a4de43508245278f248c433c8ff10cd09be112826e8413193410453c589da16329e1c3b906414f0608a816e90db09bc3d7886c83ef078c014823f03ed4efe08a8146a77b04f417753bb81120302110c67704414dbe1d9936ea773039c115808904bd22161a8889511094ede26985d50a694ed61828915925e21fe48a887ea767022405f53b1834a067c05f53af899a1cb2481c91912054eb604480e4a75707bc115801ea7530bec10753a78026188a39fc63703f61cfc9d2c853120f23f448353a386b20dac12b53a183da19cc311539f84ca2f92439c90f10e54e7637888e8a737245c437535780224d5a9ccc43d08463d4a9cbc22905013fa684182cb1fd14e5627289211173245445c539387ce4e4601b84028e4f188c3da87270b1924762548f0690172474405938f91a2177a9c6c5790b1611fa9c5c1e303ed1eee3d687baa713016c03e53878dde08a41b85385859618b401681f8a70704540a15381877e03aa062c4470b26117a061c0c3000e03129b9d3730bbd4dfe0cc83a702aa06fa9bec199075603640e0534b873e4d2a9bdc7570e8e188a9bcc3830d421efa9bbc3790b2a16ec9bac5e126e70f3c9b8c8d711b222429b7c22905420a1a9b6c5910a9a176a9b5c7b10b5e1d343e341498a3a051640688448107051400481488103020c0028080900701041ff48018006200c40053698d22114220bc069082d4d9e2f087cf26cb24a44674833922a20ca20bc3e90a6619d420b536387821f529b0c63f07f94d7e31681f6a6bb07b49ae533d87d24cf29aec311043d4d6e1ee871d055d4d6627584f70b194d5e00b80e4a6ab077c2d581d6a6a70b141b853518b5a120a9a7c2bd06454d360208146a6970de41e748c1833e23023eac7b30fa910461f48410a6930f9c0f58043003d4d1e265858c9f8b14b42c64fc39f8a3f0c2c65345909e23aa9a1c64d0086100244cc8cd11314d060e1816d002e038a427c919109d10462948410a67f19ac999533d8a52105299dc11706e14ce601f82e9028d24c60e1893081230694048427184e609c41b85337811e0392460c58d06b606da420c8c110814cd61f48410a6670fa420953318ce24cbe33c8282a6470fa49915319a6322102996c6cd050d4cae24b880f108d205640a8840a653191c362493181ca005c0b648b1926222c2993c68b0dd54c963d982210ce619dc3ea53238cf2104a990c677043d4c7e0f68220a63b04540b6531b834e078298cc92b119d4c5e09d8135003d4c561148286a62716b427f531187d2105a987d3030bc14c361f48679082d4c2e0f6867904412076487881c915f24ac45748f7921e23da984c679043d4c1e46788bb925622ea982c82b11a1203e40788b090cb247c4324815902a233c2f05303a59e2342460c92b123522fe46c88c0901b203445f530187124bb243dc87b122a20e297fc1a1034a039297ec87b122a248297dc22905054be630986190dd54bde30386090dd54bd641e8924a5e7024c34b92eca5e30cac1b2828aa5df07bc0f88370a5db08a412e52eb8f620e5435f87c6a5ab1eb496a52e9a5ae0f3241bc88b1057247c41b48119122041c408882aa5cf0e3412b4879923e21e2972c3eb07da1632971c4c30a394b86090872f0a014b7e0348412a5bb0af496dc229071a0dc296cc1970b4606aa96bd2cf11154b562d187bca5a7192420146f3909a1bc648b885681d71bc430886f281d303a400780ea912724d41e588139026224a46ec7af0b921f3a3ffc7ff11ba1812436c86d0f9d24c647f893090db24c447f886c90d724ac43552d189961402967c91f12394b3644492cb92562102964c933109323644244929925624a2963c09304b94b161c68258a5870f3c960c9291256222241ec81110790f4e2de85e087a30f4c1a083d0a57f065c2cb837703554af60cc85c1074206fa2f2c44b08f9178e2f2855f0bc54aee199839d07a14ae634a836b0b19) (ReplayFast.packedGroup 6 0xb8c1035473859a51caa3ac069267d51ce31b81f8a8e31c6c342546f88961a52a36c66b0d0951a615e8324a4df02048cd87a524de1e8ca34546b80ca4cfaa34c1892561519e33c821ca8cb0554600546380be5042a30c02904724e2aa2fc5f3097951763258206a8b70af41dc8324a8b3181c99954578c0e0812a2ac38d25d9514e3208204a8a30164a08544f8cda1904a26c21f043a081c96e8204a89719341035449829a1ff2a23c64d0409511602f933e890f00d403d4481890215d424348e384fe238aa21c3bb064951062ef943f90c62342a1ec115269923be3b688b511dd50ee3fa81e0a75f0b149d754398462188a327c6f90c9d50de287876ca86b13ec20254338c221b02611c48b184550be2ec81dea8530ef41b854238bb20762a10c3dd0561506641592bea7934b043e7522f80a648ba9bcc137023d4d7e31f8400a68318a433f48e584ca2392992c15708154bc615f811ea573043401380851001478e27d92d2a38f017c99a51c592ce12944ba49318bae0732495c44d0121247e80b90190b1924661dc92f0922f1e7c2824911809e478a487c659041923fe338931091fb191420048e7891612248e348e581ba4f4c10648e38ce6087239fc1e30e7d23861c193c891b301849a048d780c224c2466c1ed2649232e3db92b891930f9ca0c48c785f64712462c1e326bd22563d69378818b128406241ab832e06aa0ddc199037507060cc81c08f831eb43e041f583c607d20fdc1e303f507e60f181f8835b065c0d641a9832e06a21fbc3df07ed06fe0cc81be837b06640de421183ca0842106c1e504191f463d787d08f9b1ebc3e647cb8f5e1f2a3dec7ad0f79102e1f0840a8f7f1eb43df47cf8f5e1f3a425c895109520fe44a883e905b225441648ab91b2235a443c8d91155089e44382269013221c40444c9919a1322403c8cd100d208e4668822915323fc45448a191fe2282414c8ff1051218e48f886286a3247c1a84087923e021a453c91f114d21de4958876822724ac089487d925621f2417c8fd105d0aee47e82ba916b23f44884449921e112240dc9191035201648b88048ffb245c3fe460591ce1812459c8e50c092296471860491472384302456f919615ba441c8c90add21de462856e90c7231c2b744c9916a1322417c8b3099111264528448900b228c224435191060d4215dc8770575089e4318226822720bc0894003900a000a3fec7fd0005201e403800290132024001541b8ce2103a9f0c05727c10bd61f482f4841307ac10453af8f6a4eba0fbc63303ed4da61f59368a6fb172c9be480387ce200a208c06908214d861f39360a6bb019c9ae533d80d24cf208fc1a3023d1cb63da872c846707bc119421d83da087210dc1ed043511461f58450836f067c0db420783d6081a101c1eb040508160f58204843307b410c43ff87ce0ffa202c3e708091a563db8694858f07c416344d587da13520e6c1a103991f1e3d887c6a5ab0e1496a440187ce10021fec3e707f90c7e033831e902f019c40b530b80d64c2a9a1c3e726854bae2d992eaa83311cc200540f86ca0d7c1915409899614d2130c74d0ff5096e12d835704c14ffe02f807aa7fb017c99953f58ce24cca9e5c68b0d814d8e32293fea5bb0ee496e44038102100a990c05d00f521864438860a4530efc0ef522780664e22912c44d09050c2e1858370a447016403e51fd800e039a8a4c0372711104e2e99362863f07b418f9320862707b4189440388064524209843f0f4e48a220ac6752795100e8a48413086e48941f3843f245210ac913922309e601042018607284247f42948414a447488ca119148a78b234445bc91f116d4e4612882b0a6cf06bc96fc3dd03c113e627c93c4a4630e3c0f0420f83ca083a917c1e50cb2503a110c06703da0c7c110522b83ca4e4220ac0690829478e32c93de862719dc18947d38d161f4c37548df8d1a1632381c06b2619104e381922b0cd60fa446f841324561ea4914870302f6478c917914900be504a917c41327ea48aa916c52f27f9487e4308605110e239a90ec0692811237e96f91fc8a4b1b7c30288f91232237a283c5ad0a01104e381922b0cd60fa4283805f0825141e91191490e06149428351c58096198ca0c489f8b7e4d9a381d22b244e0f84a1780452852452402d805d00b247f490e91c503ca1994a0d92230f521e543d09229246248bc20d850d05fe1c84912876d0c7e244447e889f10ba102c108849304ca48b490f86670e061a12a0dd4292292506ca199228a83750bca14914900ba487402d91fd05f2489c332804524561e4c3cf9231245e145c390876d122223f442e941aa853489c9158429083e48a491287a9285650a2a19d42f00b606048fe5431878a075a47ac91911e950be913942f2452106c9128429284a4522a17c7a3245523ee48788faa85b08f4318845b2819215e42b8298853b079414e542b8c7e4f8aa14d4232445509e0e1816ea84b00dc03e54238306478a9f1c4f327c52206495888106a15086911817d22914fd63d493f4a83f0e3417953df83ca4f7aa0ec63b0d161bdc362541b85f24f82984c1ed261150669d4872127f31db49fc8860a7cf1dfc1934507a7ce452491587a52831140e28185730a0d506691187a3245201fc019818723c5505e3bf853aa82b0f9c2015413806601ea9cdc5830afa)) (q (ReplayFast.packedGroup 6 0xd8410e86770faa373c36d8dc2947b08f47a689d381f62ec24e8c26719f926ae0d281a104ce197c025820d10b623ec21a86df1f1a03b47ba84931f0e05dc2088f78932f0d641b5825d27ba26ac1ac836b04ba068c1b081a513a24f7ca938a4b13a60a0c0f6801f07ce265ca9b8a3d14ca54ac38b8f90947b067ca984997aa4e067c4cb952d1f29274ea9381a5034228f44e990ff04d2038c7e049d3947a06940d080ed0346069483481ed003e0f9c4e9552f84d203b47ba5527aa5e549c7ca53df93a226ac1ac836b04ba162c0d183610af2069424283e7003e07b41418a4d20d228f4a9793df1f2954be11c823d204541a6834826904ca4122834c58b0b0215e42c38fa504ce3f0a526c1a5034203b24e8c9ab06b20dac12e858b03460d842bc81a5034241947c09069201a293411f848507ce007c0f68283205a28f413580ed1f5126ae1ac836b04ba162c0d18579034a27448328f811356403411f8a4d2a661212526d00d047e068c0d28a4b08b654cc82849ab9f0241941ac836b04ba162c0d1819f0af206940f59349003e1214828845b149a26ac0508962aa4740cc1328faea7bf3dfc7ba8f7b04ca08ec51e53dd83460694a9a49d1a7ba0d641b5825d2a5e162c0d18579034a274411d823d1ef607ac9a4801f090a0fa47c393df2a6e3e2c582848b2a454f7e97f861b0c2a0dac1b0828127bd54d610281eb0c1a007a4e8c35906d60974a9793dd2a6a15e42c5848525fe2742a9cc3a10799292e0d181a51496293400f5537aa6e116422a8f84aa6f3e2c22d908a93a30dac0d18361034a06841408a3d13a6007c52789d12a6e292a4e9c1a114a229344e9953781b23ebc22d8f74aa6b0d641b5825d03460694a99c3e713fe007a9efc7050ddd4f761ac836b04ba068c0d28f9527ba007c0f59023047227fa9eec35906d60974a9790451f2a06940d083e707d2426485b802b0cca015c9ef9023047218e49c593dd10994f7e3068204a7bb1bc49ef820d27ba3f02a97c58b034615e40d281ed003e0f9c30684852a5e3e54a998205204554ce0cf82392a6554be2bc858b07ce12141f4952f04762934a9a8f851f0e54dc20e8f90aa6f15e42c583e7090a08ec52695351f0a1154a9b8f8aaa6b0f9c22d84592a6a422aa9bc70114c954d611d870514c954be306819f2a5e08f4a99ca4d2a63265ca96c0a3129554aea96952aaa5f08147bd552b9f323e541ac836b04ba3e040d18361034a3dfc1418267147a08ec7bd81eb269254ac00f4a3d8346069451e8a39003d54b60d181a503da007c1f3952b87d23e14a94c41d1f0d549e11d8f7aaa4b06940d193491f0a00d421b8f2caa474bfc7ba552182ae06f2a8fc2e50405547605381ac8d4b1a943578622aa370fb41f48536aa33191432184fcaa2f165497487beaa2b17543bf81690a7121fe43f888caa271edc348858caa2307bc0f68280aa1f165ca4e550d82c2059c00f550b8b7e1ebc0cb859710c554261178286aa0f0f9c1f5847c8eb3164ca6b47498e921d64311486d844a035c4364ecf8b7616fc767486d85220eb436d886caa0b165ca7655038b2e53b498285deaa0312a42de94ff8b2e53b4a7ed3050bc153ee06a84a903824c642f1482d905a236aa7cc1b723c61202a7bc64923c65054a7ac0b7036d53ce2c1857d0a7153c60e094efa632177aa76c381014206b2a75c4bd09014fbe93d9185083e4a3a274c6fb27dd0a26261854509d10a16144835f050922562c994ab11291ace359847ca9d31d7c191421b8cee086aa73c22505222382a72c4d3023d5356a6a8920a9c70ebc2e687cea9c3191c10254b3824252caa6fc72928f14cb6063932ca9bb1a842cf87c0a9b7167c44a54d98e724bf2a6bc44708c1535645c84e8a9a7084c9e146a78d621a9c31154d187461f3245fc37f0e721ef228ec8bf0a39533e2038534a99b0af417754cb8afa120aa64d2d70f79531e3229414a98b1d7c0a58326a9870f2c48ad2d70f7d0c1618289150f994bf61bf92fd0f7953063248400a97f19cc10d54bd92521f3aa5dc2572973191c10354b7870a168c34b87bea96b132c29b54b38e5e0bbaa58c447093152be09082f0a95b018c00f54ab924a22ac2ed52038ed2480aa54c0692639529e96481c0a94b19d420754a38b92111ca4d54a18d2e0972a4fc6db0f9d527609581aaa5fb4bf416b549b8f9e22c424c54998ed21f32a4bd2f7292b199c34248bf917e24caa49c88712495246228858ca91f248c4548460906320ac41848fd808223f2a46c14b0ebe0c92a45c641040552260349334a90f20a442354858c725182944c63f0d0918f631e863f2511520e332820ca8f3045c163542780c2509a9b4c06527e94c3632688c891c7018c471415b81b6056c40052b780760812881c64d22054ac601f94788e4b1c9416352a9807e192c1748206a53300f41ff528b8c5a5182937c64d0086101290dc08b26d147ee11c8bb08d2721cc14c42338d2608ca8cdc529261944161728206a207010ca0a446fa20611bc90d5103a4de4adc040919b08564a6421f8411256111be93792b70102466c21e92a908564a6421f92b1086e4a2c882910302ee47ec27985f510061574232846f0a47148c28f858ca90317d41ec81e0a8ff18fc46451e38082478a464c03d119151f611c8298a8f718dca30522b8cbe48aaa3cc64128ef) (q (ReplayFast.packedGroup 6 0x1b127eac03720a210bca9990589b3f068c0d0852902dd2fd64cb819520c23e04028836b06b21914323864320a2095c5fa84371e8931ce0cf81a101fa3e6c82c4bf5a0d640348288359033e15e41b3858700663f3428282f309c60b446398d9f01422fd24cbd05d132e54cc82e4f2b8346067c0a14dc98c8a31862388400932f065483081a50346318400f860f132e41640fd8423282a41542ab93109b8b17dc1ed81da932f265c82c4c61a0b2065483083e7132f10bc8284195834606940ca8997003e0f9c1f4905120aa318420c905898c306540fd8051147b18ec3868684932f3e040f5835906d6095c0cf89ff132202844a141fb83460694a02419583f641440ca8f4511331e8c21a905c832b07ec02881950f4641720cad051006a403431c80331f9a0d641b582571f02067c2bc85870a82137427f889920b24e3422b8195190a028460c48998c761c34342866b083641520fdc7a303f51a2617d8d2283bb1d342804051932e01448328f8103ba41440fd804300823f3401b87a320c23d14344820310ab10ac82a4203a67a080a344d061201a07dc42788eb0c66194433f420382ee3faa0fdc0371e8a01041018fcc83bb01447c09065132e0d641b5825d0b1615e41f7845b090a077411f900d006a00fc7a28fcd03f6080e0c2905c83f700fc7e683ef033e15e42c381fb0406192c835850509c6397c0958c8483f700d47a2803f06b20d9c21b90610f520bbc21a879f20b907762bc858b07de12140288f8120ca0d641b5825d14790656806819f18c200840198fcd0256067c0fd885511321a241fb4051932e01440ca909903ba23126e1c0ff08ae2f4a462d0b7118a106c4d5d53321c5231685b8419219d07769fa8051132e07747b280352046549c0ca90991f2a43fca42885110e64f7c40cd2ff1f812016a9990ce83bb01444cb81952132077421b90ee83bb077484c4631830642020eed33f083e42da0cac021008600dc020952720463d947f1818521c605dc7ff819521de231442686f1034606840c193d102de420417b8529062242dc9f09044832b05dc7ff819f0342487485b84250306433c9e890810bea0cec0ed4051932e0d641b5825d03ba54b402881950b0e15e401b803309fe162c2428dc3047a18c422d8dc5100a3f6c20d93f51fa920160cf8689825a3182318c5870af200dc01984ff047a424431895370aa23712318d3f5210e109c84a84918e0212e20cac05106b20dac12e899703ba54b46e18f5b27ea3d440ca845b1e9a010424884c5884e3d82248c4530af2161c9b087990a010656a9681dd132e0d641b5825d1b8601449fa8f511eb608f4010841b135607dc428881d00aa4bfc7984055810a03c4056405186b20dac12e899703ba54b46e1823d0b1615e47f3805109063d5422c952880a354b41ac836b04ba265c0ee8fe71e5615046e1823d0042162c0ca819f0af2068424f805507de0f7c318845b090a29246308cb90bea4bfc6e48f310b82165c2ee808501e2233c0568819103a4fd444b8f5107ee01443fe84c510ee1a24248880480ab0d641b5825d132e0774a968fe71b8608f401089ab1e9a078c02081f727ea3d441f0805125fe3cc404280f12a5d01460d2805100aa3cc4a038f38aa5f54bc79a4fe79b86162c2bc8037090a3f9ca989533833e06847cd5531806e08f4a9b952921153f9e2bc858b006e12140198035047a116c7bd8fe6aa5303fc5e94fe786b20d9c9fa8fd5083a3f7c3cf82f30f523f9a7cdc5f503b13dee01b803500663dec0cf8c61025604b46cd87551b893dee0cf8c6106b215e41b3858705e614146cd81311b89370e7968037006a00cc7c295272a523e443cc8f771ef63e141ac857906ce161c7cd82f30a0a370aa94d3f52a5154b60ee952d2a624fd47c35531aa5a10ac7c884290f463e32a97c84d10a21ff440e81230151428685090a9087642ba850c4250852431a7f3c5790b1612141ac819f0b0e1f1c28290a11b3631846e68dc50e7204c47f350a188b654dc83890a11fa61c041678da0aa5b03ec11e835906d609745d8552b8bf212d2a92c0e5050d370e27182d11b3d274e4278870935726ac02180371e7926ae7a68035202507761b5836103ba0a5e97f828683bb26ac0ee835906d609744cb89d32a4e0a5a525c5c129e10a5e0d281a1149633f20eecdc3052e0d641b5825d132e26ac4e99527034a06840fb885110e64f7c0ee80e31e6107766e1835906d609744cb89ab13a61a1ca93863303ee214447b86a308b221cc9ef80fb053e06940d081dd01da3eda0eec3c5033e06842fc81dc9b870d641b5825d132e26ac4e9952706b20dac12e81a5034254bc67e429786b20dac12e89971356274ca938dc31ef618cc010819f03424e2c4288873149a3dd41349431052d370e2bc858b132e00dc242835906d609744d589d32a4e06940d08dc303ee214447b8873285a4f7c0718faea7bf09a407882989b8700dc0d281a12026116c6c58a4b84d2038c7d149d3aa4e162c2bc8f9913a63da401b8485147a42724e9c9d31f3128f622d8d0493570d641b5825d0b16068c2bc81a5269212144d5909d1f32116c11e8d04935715e42c581a503464d242428997007e00d41ac836b04ba1a1c51e8f851e5a3ddc4d58f7f043a19b4a928f90947b06940d0823d147a116c6c58a4b01da41a2525cd8b0b02) (ReplayFast.packedGroup 6 0x29347198f3d26923d3420c8f509c6729341ac836b03e6095c7968195047203fc0268f5118ba3da42448bd498bb01440148047009a1ff431d86f7292929360148047009a1ff43d190a093a312247cc47fd9ec2432c21290b283bb07b40ee44dd89ba424421890c689bb10d421d908a8653067c0d081da852f41c40c49090809b4cfc02641dd8c760d9c2c3868b0c461e843ca872c825351f4809410da07610c48194099a1a610c484e404d808e00a40ca836b03460d640d28f911ec2432c07d8431212a4d2412b91fb203d011e0148195025207747c890f31ec2013402393232082012c9158859109e4ccc0fd8041007e4254a42901e808f013401481dd032a3e4409490f306d6068c1ac8361034a4cbc1438fbf04d2011c9a48257203e08e467e4047832a00a40ee8f61009a04a49978f911f7e43cc7ef9095008e4c8c820404787be0214023802303ca48ac21a885921be2004208810d1ff5013601481dd02520dac1b090b3052e00a40ee8f61065207b4026841f212901360ca8f9100a20dac0d18359034a0f9c322934908e2007c12b8041009a41ac21490de809b3f7c80f823903c601341f0802306b2067c1b390f705e618dc16894611b363174091884d01321ff2194c129005207748798f61032a3e441b581a306b20694820841f212a4d2412b901f047227420eec129032a01441b583590c761c340ee825706521a147b481a503464d241b583610cda19ac33481fb1e820a0c01f82670f463cd47b88f511e9a16042bc85871eb614d427f84dd0a1638ca194c1a503460d641b581dd04ae4d24028870d0c761e8ca368f9e83bb01440ca81a5034207741948a4d01ca3f9a526c12906d60d8414b80510e1a29343fb84bc949b0144386819512932fa460888fd851e2f5a3a3c19f034207620eec70d0c7615e42c3847111fa0ff436387a303b90ca60948f691e5a06541b5836106523d04141865f149a3cc404280f1009e2394249933f1ea10ca60ca812900a218ec3868f2d06521b0c308836b06c24bfc143821c86533d347b4870d0c760dac1b085790b0e0ca43a38f410506099c4a4951f25623db479a850509c638d24a4c7c306b20d9ca4593dd007e0bba3a3c35906ce19b4a4593dd043e1d3c01f873f86720bba194cf6912923cf43a3832904721ee40158fe51e921f0c7e48f6d059a0fc439f4fe58b02161c189935d0f523dc479c85391eb6143c6844fc98f863db4390878d1ee1252679e82391ed20dac1b08f41050627423a3cf3d0ca219b43358f411ea2099c02b94850c731bcc10643298c72518411c802b10a2207402a8f3128d60ca47a8412980a21a2c37d812912921d1a7cfcf9f0852107c8484f9fa10e10d485749498c761b0c33387d70dd51d1e02881291faa00a47b09095083e4fd4859412980520dac1ac812904ad1b2637d93ec825306940d1934927ea04a47a88f4d1ec20ca620d87a31eb504a6094841f086a42cc3d190ae8253421c84a84290f464242014c05106d6068c1ac81a5025200a4194934904ae3f52194d3f5053e10dc215933c853f3d4420e8f4c80530144094868b032a0dac0d1835906ce161c0d28f7707ce19149a48257053e3cb479e8f55047200a49458423087203fc4288f511eb62074338936911fe3cc42938055128e114c31183fd0d921d1c396429f86b20dac0d281a31eee4d2412b8129032a068421f843d085640348638f8b0652100c85481e304724a2c9b488ff109a3edc29489491746021402394491fe904a60d181a502520a7c9a48f779eee10dc21e908a9eef3d542178f4c853f04a40ca819f03423ddc7968f3d1eaa08e4945843901fe21447ad8873053e0f142fb81da9eef068c0d2843f086e10f4215900d2116431c7c590d3080642a41f3823925162144439829904ce40ec0f6919b003e3fd402081771fb104a60ca805106d60d649c6825727c210fc21b842b02523e347c28f8708e223f47bb412986b20d9c85d8129204e439c84e82390c8a11c447e83fd1fca13c48838a3b85e60b4467f4129a65e3e7c094901b14763eea7cfd01314763eba094d32f06b20d9c3228dc908e201041fe84f105e604a47e48f9f147708e494589d327bd04a61b58361265e0a1c0cf812904723e8c1348c47014e04ac6fb412981f6008ca93881b109e4a2c7d18085008e09a40548a37147636140948800aa4f03ec438817727be0a647d0919b20d142ee2c585810af2161c48f90bb0c5a4a2c3299407909e5016475867ea7c30d641b5938d04ae065402883671e5a3da479e82392516214443993df1e624cbc7a88427083a3d6c7a686451b9211c402083fd1e6a13c47b682f305a21c446d0538d832a01441b581a306c206949a4938d1ed23d3420e8f51265e3cc414382690e2234729c6c1a503464d240ca8051086e10ac843932f0e224e32997c36b06c206940d080ed265e0bd29c6d09d06d60d841438faf04d2347299ed3f5210d3f563228fd4a0d713c41fe4fd39fa6367c0bb8ff09eef3ddc0bb8d9f1ef1403608080fb1f153f9e07a80fb1ee93f6e37c866f0fa53f5623884e8932f1a2c9d042038bf207620cac203032a41840288997086610e45fad0511b9241624cbc43f08663d1401b905084070654830899717ea4174028836b06b23f547a28437087a10ac828905920aa010c020847104ae3f3410186110e22)))) (q (q (ReplayFast.packedGroup 6 0x3d92055cf4d07ee0a7c2298f610e0212d2054c1951eb6031c7a2804706d60d847a0828104ca1a4a013c81b004e200409180a9015608d411e823908a63d9479e864709d11a4e0cf81a103b217d4205cf550407122c5f241958a82101c02380290b02161c0ca8f4100ce3ce429b850d0406308c7aa4203805206547a080671e7214342a085810b0e101c29b8f2d1e8a0dac1ac81a10406098c1348f69081609747b2823d197603646e9440b8ce61b220eec68b0ce60d841b3863b03ba4e843b98324840700a40ca8f4100ce3ce42a085810b0e101c29b82030426102c34947d38c761a12349c50d1e5a3d141b58359034209747b2823d1b56055465d440b86d6031c1b0828708161a4a3a4c23929c23cf2349cfd50625102e1b580c706c20a1c37d868b0052085c0098005002a0d641b3858704ae191c9d0820708161b043a487d30e59102e238831388363d32101c02900ce3ce428685410b02161c2038537008e2f9a0cac0c70052082c1b0836b05023d1413286651e5a0214023804511ca122c2498f551ed215042038f2d1e8a0dac1ac85810b0e109c2048f610e02199c07593ed04ba3d9411e8d9101371ddc29a40478136011c0ca80f101ea3cb20cac047013600a40ca8f2d1eea40340308f79033e06840bf8f9b1f190656023809b033e068407f80fb04063d52023c09b0052016c02f8059032a0c4ca9980471f0e03c47d8431386263dd407f8fb6862703c407c8f8a832b3de40788fa0808f026c0148059032a016c2c0858700be14dc0cf81a103b2075c1b0836b00ba0a041b3850d008e0c843fc87e901d641a466281551c11011e0cf81a1008d06567c680f11f75026e014804506d6067c2c083610b0e06847c081951f5203bc0798f4520b2016c02e805f2a663fac816828120aa417429b81e50cca143404d8cc501ae33a204dc3e1010a0354069840b18d2226c0a6809b1001065602c80611e8a3fac639817f20b900a6014819f0342080a094c645006e3182023c3db03ad00a601480510b1615e402381ed14fa11fc0948313032a1a4c86541958052011c0f68a7d0626422c0d181a5032a00d400f83e9123d06561898f8b032a011c09488e31f6e03c401481ed14fa162c2bc847f06d60d643fe43138052011c0f68a7d12a60c4c4e8c423085e421a189c195008e162c2bc802903da29f423f831301fe0dac0d18359034a0fa400f80350ffb095c0cf87fc92a70144023858b0af200a40f68a7d08fe04a434988e3032a0c4c07f836b03460d640d2909508ae254c1f4801f006a00cc12b901f1fbe08e47bd49539f7e42cc2458c168d2719cc34586928627011c094867300a21a2c2c58579005207b453e847f06263e44349c63b0dee38ca189c047005207b453e8a7e8253254c2c585790052011c0f68a7d08fe06541b581a306b2067c0d2831302523e2c86589d107d2519c00f8263006a095c201928b188a341442880a30d2527464a98129219600a402381ed14fa422c48fc41d215104a6014804706d60d840d281a1025200d40fd891e82530654014804712a60c4c2c5857903da29f423f836b06b2095c4e8946704c62eec07f8dc3212a404c09489d325152eee7c88a7f885e3e124e8c58b0af211fc68389d11b86421c244909c862708d45dd8a7f06252eee01a93dc94ff07b453e80ed085e29367c88239203d254e023836b06c206940d0866d123f549410e43139f1608e420140ed86263e12023d2ff008d01362c585810af2161c7c38239123d011e1ac836b009a095c0238029032a01441b0828112a603b48348a4d14fe08e45408bbb085e548a5ddc0ff128e29f2540cfbf04ca410253fd00904ca3e8a526c68b27d503b60ca895306c20dac14080ed06b2013412b8a4d0c2e28e411c9333202d29360148a4d14fb068c0d283e7006e007a526c047032a254c07f836b06b2013412b858b033e15e423f87fc92a70d841b58281008e06547bf8f7501f21e7e1328bb281db011c0ca836b06c24bfc14080ed1efe3dd407c848b273d03b61b0836b25fe0a040768359009a095c0238029032a1e7c02848e78df21bba3cfc1a3034a10644a9803703f6007c30e879f27d241a451c8a7f0472239a4a9d0131f5e40cc11c848b04ca36323fecb8f1776029c5d8479f86b20d9c2118421298e407c86f84f109e608e487b8fdf05e60b4451f40eda5fe03b2189c239202503b61ac836b009a095c028858b0af20f9c23f8047032a0d8414080ed062641a4a0e879e809b011c014819500a2162c1b581a306c215e40d281eb269200d423f81fb003e013497f828101da0c4c83493ed0dee1e7e3cf842320811e7e13284191f5d0c4e53e8a8108ae122c7d740ed9efe3dd42458265150101361f481951f0e421c07f845712c5011e7c58195008e03c497f8fb6808f4bfc81d8f8b005206541b581a306b20d840d282811f6e09944a9894f003e00d412b840304722f2a014c19506d60d840d281a1008e01345268f552152403462e90d300520a0c81d80ed04ce3edc2498be48053011c5268f55009a06547c580290ffa0dac1ac8fc904ae100c11c90a90b02161c3cf8817062614fc7fa90db0a2e34223cfc40304720d641b3907721421e7c86b82ed1fcb0b3467f4fc9808e01345268f552152068c0d29349083e422a4e8c9d11f0d38ce37587d70d81293602681a3034a) (ReplayFast.packedGroup 6 0x1054195866508623ebc7f890a5091a0bfc70346659fea05f4332907683f700bc23a81fa903319ac9fd480580c64eb23fec015274d056e042815a8fa711d401787d320aa107c2128bf48fa711d401787d320ba10ec21a8bf48fa71f4c0348feb08ea02a433581a3033e05dc7e681430aae103a3e9c0a9005e00a4a00889920a111d63e9802f01520014014803d08ea1ff420f843121511ff68438425211511d6386847509710836915820d0cc6442a3f4c6c101721b0a3e9c0a90537001499f41dd8cd628f2054c06f005e02a49b187d3085610dc7bb81dd210e0a6c00280391fa51f4e054802f26c6425421890cb03f610d486f841f2166001401c8fdf02ee367c7fd46fb83d600ec00f46c98c8a232214dc1fb005d03b60d093ac815302a4017829b01da42cc21e90a9086e1c0484340ed885600a400280ed005d0a6e054802f274600a4002829b0d9210ac076c0ed084a432a364d0b31f0e10f421b90a9210e3f5485d40ed8856107c6e490948153011c014802f00ca03b405486f9178903b6014806b0d920d84032836b0502001401786fb1b9203b48208437206503b607690f3086e4272076d3a30fa609ac67e87e901da10dc52647e9a0c210dc82846fb8d1619c437d86ee8fa73efc21b8fae8d9300a403280470fa641843f486c901511fa601784370e0241423e9c02906c201941b5806b0502011c364906917651e7e98787be8e934c0c3df470188e24d0a364c361005201941b5806b050200bc345867111cd093601d824c8c7300fc028463180860142274c78506550aae387866d0fa509363238255040907ee23a93b080a30934a70404f8c964412017c02f009e42640288fc100ca016403081fa80a3013c84c802f00a23ffc02d80691eca42dc215842921de0aac871448b8f520bba028c051009e426424590cf09d203bc3188f9489d318e427480c70916433c1b583610d922ecc1458709097a05fc2fa90e28d9306845d080d9177918e606384e9208a0dac1b0906505021e7a274c04f213200bc035805d00ce07ee85b8f651ffe10ac21490ef09d2438a028c0811ec9013e017804f1eca10dc20f843521de42dc87180691ffe05f43d49080809f00bc02f88c4805f122c867805121de00bc84c8433135500be0178f65009e01f2017c819034a068c1f3804f003e07b4822802f1f2a0144877836b06c2031c077842b216e4fd487f828b04d6253a027c05121de00dc7b2843f21c6122c402402f80a243bc24590cf0c6242640178031086e3d92017c05121de122c86786c9216e4fd487f865307d218c484c862b0346067c0d281fb017a1a4c00f82f5046a41140f58fc12046013c135802f0c711bce379938a8d93014436490ee8c6300f431846c98916433c215841d1eca4264018863188e64ec2061c36b06b2067c0d280bf018600ec12c42aba8561ea43188fe280a3122c86780511eca4cfc85b82ab0d9200a2155c48b219e1c6c0288f65267e42dc97f84b905561b26a3f841f21310aae38d858b06d6068c1ac83610af2069424293490c7e51c412f86670cda0a2c15540518b1615e4a0880510e36509424284b88d27068c0d281ed00d6007a332c19f0342371231cc6392715122e0408f65087a10c421d848b21de42648718fff09d350ac0bb8fe28917109421e843b216e43bc90e90e2891317340e0440b8b460e143df43f782ba1da4803429da59a0f3214dc85520c1077621b843f2121076e7df84231f6106562d187be8157219c44740a983422e842c5836b0b020d842bc8587050e2ef45d980d91f523edc7e19069091201ac7d8402b84ce215c91540278052009c79880471e5a00ac13180aa80573cc47a280631e8201140328f510cca083442d887301523d94002802a8157068407440279e5a3d140238029000a009c7a8806b1e8209940558f611222216c43980a91eca00ae015829881573d1401480271ea201ac0348361018e0dac1408f4104ca076c79c8f2d000a0d64055802b19fa065412b41db9e723d041b083671e920c8417c8d14832b1ea49588f5b02f63cd2055cf450052009c7a8806b1e8209941b080c706d60a04796835904ba3d9411e8cfc815308f414c4055a8620a72013cf45004e3cb41b583590342015412b8f3d0472328406c8d0680ab02a47a2802704d23da413194bf01563d8402a84231ea901560548f45004e09a47b48263297e02ac7b081951eb6101c02a829e815700a40338005002a0dac1ac945303ba097202acf2d1e8a00a4002836b06b2067c1b38dc927b24f6c12e8f651e6a3db411e944714763cf2013c1951eb654cc013402b846a1d22013c0290152009c10980671e72011c0d08f55091651945d44027808e102c0ca8f5b0bea00a405480671e723cb40428047008a067c0d081db078a009c06e8821113a00ac7b4865d264a330a015c029008a011c796808501ba208c43a80a91e8a19cc14d93ed1e8a3cb41b5835904ba3d9411e8d8c804f06547ad85f50342067c0ed83c5005202a40338f39080e0f8479680851e8a011c022836b06b2124c7b4867300563cd402a86fb053609747b28871047a28dc01340559e5a3d141b5835903424fb412e8f65047a32dc0aa81791b0e0cec7a4402b8bea00140cf8f2b27b213d426b8f4d1eda00ac31a80ab112e2074439829b27da3d9411e845b00a90a6e37d829b047a)) (q (ReplayFast.packedGroup 6 0x1ef42cf8c928113289c7e986e10d2e02227ecc7bf25ea0c227eac57129953f4e3df859f1aad104e20981cc9f9b1edc11683709f930e340ff875305d936462e68d908d27246c493869314f93cf605d8f3c9f87222c1e74fc1894e102424b4fbf81264d427ddc3ab03813ede96787be9f63068c15f92da9f47168c1c28fa303553dd60708f749f5f536c7d5d49317e93ea609c94f49f4b07cc1754fa3a5ea4b527d0c1fd27653e6e12f871304ad3e661c686b103fe097a7cac06704393e460998139003d022615188e701113e3e2b881b683774b340dd4f8d906e0f3a7c5d2cd079d3e1e42a85029f0b0e3c9de4f81a59a07027bfc7df1af92fd62cf86a117e93dee1c6836505b6095a7bcc13d03c1233611088cd00c60a5a649c72f0eaa324c3dd87bd0d2e166c5268ee69eef0d941ab82ec9eeb037c00f4f6d9e5a0d941ab8f649ed30b043964f6585da0bbc01f820494b7296c52f86229ec30ccc6d64b6b96d62dbc3114c938e5e1d543de92d50b36324a209c0c70211030e3bb8412811308a41c692fb050e515412c81ed0112018c06181fd289a4b6c30a8f49857e007a7a2c38d25b64bbc16086229e83167c2cd8ee6904f229c4134f3d8b6a06da79cc24d05e53cd639782f29e630a546854f2d8506374c1434f2ba5de50e41b84e338fbe35e26e9c063043d371641b83d09b87342c6ab8dab852a23826cfc2c106e1364606981c0929b25341794d0786e24bbc1168622853b0a749bf4d05a7120a5a674d2cd0791331601e84049987005c0b94cbb8526346a65bc059052d31ce02e821898d303542e581c093a316b44e84c618bae0f0c3ea4c5d827a06da622c6e90c45308e149934a97eb02945f3c4a329ad221e3508886977702940834ba9845a51ba540c1af090929fe1ce92e894fb204c1e64a4d872602ec12e48e186f2536c47089270696204c1e74a3b87760dc24e9c15d0b8e06fa4e8c1e113570e3409e80bb036d040e06380df01c2040c00f8093027206da4a9c5a329d92546311890f042a0c8a4a6c36504bd24c616d825e923f096c12f8229055d243e3b9877d0c45221e052824490d3221c43448fd857a510a473c38d054607fc472c22904b11b8637086e30c4523162da94f8913f1ebc44f48bf86f2545a44ec5bd29f51cfe3aa873e8d931924364458b8b62162a23ac5bb08e902a631b80a891370a4c47e475989421d62436c5c910d922662e39520905f0df4a4e41138336044a264c3e5099106761f2882e810f067404342bb83d20aea113c1e7044d11261f1844890470e04411481b8b9a206a37dc3a90df50c261c2830880af015ca41463d8c7618f244bc59b117d21d6335928890b70e0ca6e48578c82081a20ac3e90829077616f81dc82b719240ad48558086511a104c0430411208e2d0951c904304ec0db473f857a04f439f481b875e1f3240cc3850b4620ac96781ab29664b523e9c59b025a0e140d546fb8b8a526236ec375052a0f22364c3fd0b6a53da349c5cd259624a40df82fd0f990a7e2d0829e8ccb16fc2ef458b827a1d5428045798b76165c2ef456f9f1e3e342c64149829206fa288c1c1290e042226ec5c702ae06fa262c5490bc512362ef8477a6ca1f3223ac54325c50d8622385990add0c4e1418287011252b2184c5a303590c1e02084f9298d0a7e05181ac853714444314297878624c2106c46908ee1632101c30906920c1a0fdc6870db9077608b872483b7012c487415b808250d2076c1a3034a1bea054c2d103f101360029332808f17643fd4027805e011c0268081004e3d6c0768f5502b602a47a89401085a3d32054c081008e03b4054415b8102011c0768f55009a3d6c086c4391ec103b60238081009a3d6c01780ed1ea213140238081005e01347ad80ed1ea2009ca3f831281db009c3648f4d086607747b040a9809a3d6c2108f548133026485790a9085a421a04cc09921221084845409988361064863404d8132013402f80ec8133011c013802f26c6013404c8f612a663dda04cc0270c7619ac14d80990d0901360268047021a00bc0139363053d0136076953301520434017805d00b2056c0ed903721523ec4488826501f2216c43989d1053219149b18235040a01320edc10d2a6601640ed84231f6d076e086953302b6017402d804507c200bc20e8423211640ec7fa864527264d8c0f2891109e63e2c42c92b91fb1056e82a842320b10436a9987a32166011c7b0906106d60d8486580ed00ba01640ed8281150203e410140eda82200a2054c005006200a204cc19f034a02f402ac6b7017d011e01780a908ea011c3d18f9f1b924282023c7d308ea02a4017836b0b020d842c383e90cd61a4c04c8029008e011403480650502206483480ed081e2f9408680550a72056c869843b21cd056e1b0836b0502011c1b3879506422f7c0ad848d1fea0be483b415b9f420be47d54055a0d22f94086894d12a20d841b3852706562f7c106885910b6208402a858b0b0215e42c38f991f86400c011815a80ab067c0d0865f00a9043681d8fa5091a4122076c0a908ea02640148069005e372433585810b0e1e8c07687950a72103a076c0ed086a0a5a076cff702fa41ea04cc09900ca03b204cc02f07d211d434980a906d60d841408819015251d41f484750d261f4c834836106d60a04017936306ce07ec08684dd0132) (q (ReplayFast.packedGroup 6 0x23849cf486582720bc401a903722ae47fc0bb91e490b70a1c6dd8aef1d763dd47d48faf1d611b8e9c68241210e0b040f880890ea61b8c36686e11ec22bbc5bd8b2d07060a541d185c927924b5a371c75504821cbc9c68365210e077c15f836903e250749a38089050e072c371943510b62cb47d7939e90b70a541bc938d050e1d543978f751f52238477b932d1dcd1b8e15f81f11b762bbc75d8f751f523ac47d5885a848350748439347071e067c9c680890dc62dc45ba8de91d463b441ce8375052a077c199904f0dba0dc4445888d04462194419824118ba46b478a9017024204e40998f75239603bc2a881928dc71f7c0449087268e077ca0e86e3071e0bbc0d881af14b61b347b082ed0df21c147b6864d09024fea7b6c0891ec93d866dd8f611b5a37ac6ea839d06f21724795cff70f9d296e9c6808914b6183430a8f6c94b70e3c17681eb05de04cc09c938d01123dd4a848285003e019c97f8855039a15f424293fb1a151b8e9a3908727264e341c7941d033e1dbc04487530e8a50c43718a5b0f363cac5778acd168e0a54199855124913cae3b786231e562bac56582950666413aa18c7450ea61cbc9a3908703be4e4c0449435070650c45778b7b168e0a549965431a71a5074a009347071e067c3b786232872500409c9430a8734d1c1c7808927d23ea49fd54359b763d846d68ddd073a0de42cd94c9079950c60998f752a120a1410b801ea83b421c914938ca80307bc0f68282a7f735847d78d56a7db0e3c62e813d256d4faea7183af0b9a529a402c287100a0a0a9f4c2eb267a08129f0c2812116017477a4f419e8241529eec6470d854f6e15e87530e8a25423b7c7b70edd4f660b2815f003d4f1e845806705014d1e84381e0a6470e9c6344d9f8f6a367a8d7c03900760bc2845d08b050d4246117950921170a04339821e846716b49a3408d811a08ca77ad08b212203bc07b91ae85734c8c77a419b83360ae44404fa98b6a0e3c7d4538d9c66346c0448d0b271a35f29ded413276f50440db53b189964e9e9b185049ec33d846dd42fd85fa06329d2c375079d4e8e4228833031d41163f181de96270eec8224b0f961e2c4c00f539f833e4b942da8b12a7271d547c2530f8eaa16c4987538d90da358295bd33d256e0baa9c5c0d101de201c0a7818aa6931fd40ef4ff18b9a0ebc96589291fe14cf6175864b05dd4cbe1dd832284830e3c04981af048128ee15e8a3aa65b4b5c2cd94c8a64b029408384a31ac14c8e2518bba84870bb41b881f30446090a987c13d25714bfe17686471ec94b8e1e281e0a5af0e8c1e752b98aae4b42944c5d5039948763bc8324a3f74b5c1e7519fa5ae4b528cdc833031944861c1885b278e221a889c5d502d2073241ec83d12651f0641f87c0a21703f489151078bae4b92334c6670cd1441641b83cc8293171c0a448319062064a879c59d21e543fe2e4949a91db23dc47650f78b3a0ddc879c12d035543be10b828aa1cf016402e8280a1c70d9416e8258811335e43f58088997732ec6a65061871a07f483050db8c2a186c37550d78ce61bb2869c5d502ce0732867c0a303510a7e1c2829ea1770e1496c4f6989a21dc43a28f68a16f1e9c29d50b38f223182857c2a30ff53fd61d785cd1fea538a854c41d22ed41961d79064a14b0af419050a18ae606da65bc05b196d42761f892789fb30e142d18fd88f83249c3e0509980aa095a044c089212b421c6a65091a242467c07e91cca117448488980f322b119a633487d4a10f1fd46bc49ab8b6226aa840c3710b1202420aec5c7075e1bec0ae8ff4a0f70b6c1b8507783fa0bc2838c7691d9141ae1c681fd02720baa834c2bd0ef20c8a832c22905024bec06386cd1e82122282ec2150505416614382810ce6017410f501ba362456c07791ce9eff00cc1784f41a592538a044c3c5011132be1e0901a811302246bc4c93877e4b6a473c6b111cd02266bd8f7f03c2067c5138a2320b202241968fa5206d02261d18a23144e0de40cf83cd1112222c44692cb12524b3c419905d01120ce47d240899446289c15182291a7a1bec82a8d71195e0efc14382831e5a4c2430986070d021dec64980790f4e0222649c229071a41249db8f4103fa3dd2044c2290546324c511838d0f5615040c9808102423d2c79e8088a0b33dfc151822903c2067c6be87b303be4b7482c4f4184ae096405d86971e821efa649c72f1925418605a8256a0bb1b343e785c91ac141661df86e520123cb27bfcf7f1af541163bf8169064931762d88c5c9eff32ec1bc8d1b073e3dfc1e788891252411282ac5cd26fd41462cf84590f7d4126265858aa08b3ffc6b0421984364c2c10c80670a75410625381089f4b0af47e492dd0f6a3e9281dc39d06660f3279ac1211e69080e0ac8769040540de1998d3ca0674e9439e502d86f21ef2813c7850fa9408e2e487cc9f4b0af496e83b90f6e2542120cfa50481407e3378786a0371ba43738f44a02f024c05281b70b6a3bd2809c6b704b53e367c6829ea01b1ae43e3500987821ba4141867718c1401e3e1825e919b0f0c2eb94bf119a3182801c377053d3ffe2e4949e9ff70e846344ff794fa24d27fad2c9037d3fc640d948d037d3fae8818fe78ae6160c2424fe38e321eaa7e1c82b052a3f0a7efc1f11e911a4e1d186929fa7538c99684889927) (ReplayFast.packedGroup 6 0x511e1d58a4aa8870a445dc54398b2a164c2c88eeaa86b06dc00f8573023d50c62e083a129e150761998bb69b7736ec5d953fb852a0a4c67e53e186ea0de45ec44418aa601e42588440a79316ec28c538d9b120e0c70e4cc3801e330a6ddc28f17611d0e3a18dbaa12b06849c681cc832b0e1441592cf061206540499094a76b06bc282531f80ce4c7a9c6c37106324e3278fc0071e3d4e7e003800501c94e3608d87298e520b1a922c5c901ae49129c5c5af09f91d76321875c9127224c37d4f3d87263cf2410c5b1072602d44104d91875a36429c4c5d5279937a61dc8de8a6bb504c0198011028d4d1e3bf816e82630ad4098532d86e60b5a992c3c503bd4bfe01f8256a5e704840f982d2a5b30de43df52b78ee2134429a524b8ee21dec35347278cea1c9a924c12f05110dee112837b06a1293635b8a4ca48b1b6c24c52438a7e157243fc0b5036d0c0e15a839d1bd621fc1815231872a0dc2901c44b23ff16b425e848282630df40988ea2a3cb006400980e2a2bb005c00880e69fa71ddc7e951218ef21f52889c5ad0b1a11ac28250958d2e096a395c72b09a60b1a848c3950d7e36b49755087874623b2120c3af04813cae1d18f2a8e5b1e3c3cd872ca103185c30e86eaa0e31ce42cd812f25f941561498f8d86ee3e32824d2d925aa048478250379d464bd444b50278baa3f4a476c335220a20ba43dc8ed0d45126622384a3093104c6098887a9dcf0564773501785860c927e9c55727993eae96589290912538c0638faa902320441e84f0da5963c327d7c20d09f9226606a88989f571b341454f6d8b422f9a7b0c3bd204d3c9e33586229e3f00140734f158776444a786c8890db93c1639792b89def133c26682c6811b09f40464ee787521da49da86fa9da3084c1404ec984524bb412c803b10ad37a696589291fe20d946f447518ea21d0c52f4ebb83e6096a758c66d1ba53a8e1be859d026206aa743c5a302625362719c82b111637ae1ce83cc9bcb0e142d1882b259e37926f4c3af1fa5274e1d389d29bcb0c2497987be9bbb1b347964dd58086512a6e1c2b50b4604ac417887b90f60b5a6ddc7510c451f062d183850f820c226d6c25d04b200eca2e4c4587da0f9c27e4b75807600e41754acda366458c07791d094bf1b9c62240899af21fac044424586ea091252ec0050285296e1c892ff0f8d29668ea91b901de460a470c2ef007e0bb2443c1af256d03060078005018121f62e683af037d21a61c8875b0b5e1f1a432c031264112261d7848890b70fec09f9312904f16b424285830a091b8e41b86dc84830f349669054824f40dc6a641038af60732044c1272462040c0938241271a0af419c81e1057206841dc8089144621f41dc833914460af43b78a2727b5090609381de820735ec09381df03c2040c146938d01120ac43ef871d0e2634f46a68d7d206e0f446e188890b6a3ea449495070df6288c6b8885b03865434111c22f016224aa101c72f295d049e1ee810384060ce46bd80791c66080c3d287910f4e1e7404486e3048207840ef832d0ff6049c6be808904820cb411183a30dba2384444888f111a24a441488331a7a4e341df838f065a022437d88270b921f3c36681030296070c0c58285050e04849ae836505e6181c1028fa91aad040e9c683bf280235c41df838f0baa546c29c81cd0ae6134c0814827877e2cac59688651dba3c140e18fa92a1a059c8484223811209049c68aeb1d0e3aec7d78eb11f52209c0e19389044641c48ae482795d60224120882702b2480a093c08914ba29646dd8dad1bd63d846ea837907460f3436686d50d9e1724444888b111e223449492cf105220cc37d87cd1bca1d8c8248ddd286a166c39a87bf0c0a22cc3ff869711e61c7c351849f0212042c06580d1013e2024093938a90cb2cb4782885b1db9209e4138eba84472bbc1c183bf02ce422c111822f2a1a3ea47588bf510d2221a413c08904824e341df8aef1d9217540e680c710b63ac45fa88272649216e1df85d5039a038406f8fa910b6007c09994e48dc70f6c1014301824206da159c6cd018e0a12101d38d01124d1c0cf838f210e080c15e83b90ede0acc5b88b7503be4f6c52d42b3a68e421c10182b3271a0ee415e838f033e022484a81df14b61cbc43287b30bae0dc4111830114be44849cf430183be0af452d83010dc5296e18082bd05720ee41c7819f10fb0bbc09c8133035e21f43068f6490fb007c7ba822f2101219615e830106f21cbc4328b7b25ae222c96787bd0b364fb45a34865857a1b8e1c783b9033e1dbc9ed4301877207b4a8881c321490ae60b294d285670224120cf311a99080e10190871c661fea101d41d210e4d1c9c6808904820acc1b286e31bd23a8c768839d052a077c1998f0d0dba2224447887d10520ae414382810dca082c793820306023c7c0a59288857302246f4938d018e072c42d82b88dc71f7c371485b857e0da40f884531f524e7c7ba46e38482421ca0e93470dc6216c04481df0d9a3d846a6829510ca2dec5668b2d25760e8c2e493c890cb0a549c682bf05820d940f886e10d0608047ba82810e0a21940d793e090cb0bc432690372612490c922841d2495080609c820105e1216e371908703be090415f836906ca07c4a0e9347271a022414381cb0386342c9c682870112216c14a88651eea))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc1f486230ce215fc2bb858906de1c9c7b98f571ebe0d8c1b484111e760cac17f95b50e3a34faadacf6b1e860db41b182832b6e3d1a325cffd085e10cc21b864b290e3d5a325c64b0c8e181c31583df06c60da417a9459008a01a4035805f1e763d0c7af8f671ede3ccc32c86f51ed61a1c13595ab1ee61e5c190930cab57079439082ff0c0a21841084ffda8be3ff4a438f62a8bf07ac3208f269ffb10d4218836d06c6433487095ab0f2e43f42088ffd2b6a4c2482182ff0dea43d4a2f9063050656de1338d14a8bf1c74a2f46f58f6e1ecc33886f50e121baaadac79706c60da49eb832aab5710448d2530d8f6a1ecc33a95aaa34b56b483f50d58f6e1ed41f491a4a0b73d5c21c8f5e9f73416c488922b21aa42ac9b48fb89b93010c1b6835b1b914406313862922021c0486c46f58f6e0db41b187b30ce24da414086f49b934c346e4825c9fc31e9c870402b846a565c326804b20c619c487a8fe11f262324866810100553f86acb867121ea08d4025906301f600aa077c1851fc1037602580ef09260372ad9c18921c156c60c18fe0ab5f1e8cad14f278f6e1ed41f48f26a7e323c49f85047a07a40d43809046ab5b05f47fe55ab8a4e1e1aad4c42b086e4222ad3c6270cfd5696870842b1ebd568ead18f5f2162107c84955a3ab463d3c2149088ab47106c21a8f52ab3f567c849842f2191568683e842720e9567e219843921195676ace8423085e4222aced0ab083a4232acdd59b083a109c849559ba16210cc844559982524402acbc7b70f6a07ac1f3864d0c45565632b86592071564e85c812921555646872812921913ef681f905f12223ef2ac7d0b5212e107c7b1558d8c5618a485151a9847646a2ac5c64925a1562661a86a11835561e16d9478ab0b199c37f8684ab0719949b88deaab030e842e09374995f1ecc657557f87123792abec12d21764c14aba46ef871a4b6c7e686ee8a5f14bca524a0f941e55ee50a832f14110376042826b01b955e63bf816c8497092c42a557785a247a2abac5430af155ce41590ba9fef3fdca6855298b7e54a4a6855718b0615d427e556f896255b62558c1aaad716b427e556980f22ec252ec01114b9559e03c8bc4aacb06a498285dcaac705541d39482aac316ac0db52d18b4a155496848dfaa321b043db88de9dcf0ad4773552d8e9e54b2a84c5972a121fac5cd555f878a51b2a37c66b081d1aa6354946e8eaf1ae43ab87c6aabb15640ec54d5912e1ce4a6a550f875a1232834c33920d1433e2d090cea9f70ddca7d4fff875a3ffa39fc38f0e7d02a601680a886d70df4a87435986d6009c34b835904b90c4ea0083128f3f16543cf555b871e3e447ef82f2aab312ac2f155578752380aaa3c3772a8d48861ce9220aaab1dfc29a54bd8b7e52f42ef55539aa634d40ae8ca8aaa30e8c1cf839d1c1d553e8b7842f231555361c187bcaa9716542cb89c4aa930e040d654fb870253ea7dbc3791f6d551e88281aca49b49348ac841f249d551641587d2aa871924202544781a6511aaa0c5bf0b822ebaa9fc5c1271d54f697a94daaa770e8426e553780ce4f02a9ac82b0612024c1c6825d06ca2062963c81906120d949635111a9b62f427ddc0d31f7503c677a80f501e203e488b40ff820203fc8885533801e001405e5485a90a17828d2c6790c45449ea999250a2330ebc44f501ba036446489380fb2349331623d8cc4863f0c7c29a5443a88654cc0809126929b25341ff5533a8864752a98d4e129df45bca77918aaa5f181c988511981e203d488c552d87221f1aa94d453126552f6a5e88ceaa4f0a446e055258b7e534292cc293052a365a463d24722b248dc92d88c724b1548e1ae835305d954862df83a326e9547e9b883d0a9eb07aca7a4fa1871a09647d0825caa3b16dc3e3551b8746227aa8bd1af276554462ca85931ab554262ca85971739541e1b282bd1e5953ee1c28dbea9f3002415f813727d131761c78c5ca6f3133c9bc54f780f2064251dc43724f128660d08a3a940f2864503829312895386a70927f083e4a4aa7ac1ef04b153c6a70916f29df10748bc54e1885610dc93954dd8b2a16445aa52d786f24b5aa1ac38f1f223f7ca1a54d98d2e009aa6bc5930b223062a33d4671815534e31f9414a99716542c88ec4a9930e8c8fd4c858b2e164c2c88c84929b010c4a654bfa22a455c07f9162a1c70e348714b0b8b26164458554b393fe0a5450a448d8b7e1232a57c79d05e552b61c78fdf05de0bb40f58f90a94f16d423e549f8b8220540de4a39852a0a4c51c5379857e4de2a4ec8550a090b9617182e4a93716542cb8593191152662ca85931839038e003800501c5341e1c68d06a92b280c14789fe992f16542cb8591192d524e41581aca91b4a3494d842b2305522e32283fc998b1914662548780be121aa42d319037d520e2e094ef037d3e061d08f80806b00d491154298f660af4a14547d8386047a4a6c38d007a01044a6547186ca0d5c179546d8bb20782852c06100c64292a33cbe3051e2f4a9fdc5950b2633926ddcdbb27f50b969a182e50a0551962ca85931d6951861c7819f1e934bbc7a48370a8a722ac2f0544d8b821782a21c0f501f2460a9fdcd172886340a6ddd3fb1b7547ee1bc91fb2059512e5d08ca90526328a910c333117d46c68d8823f244151262f093190381) (ReplayFast.packedGroup 6 0x25c22f8c3e907ce17c48b791790832460a2f8c3e907ce17c4212843124e517c61f483e724f2107c94643a787d20f9c7cf8f5a813317041d3948480ff01fc021c5f707d20f9c02185f10bf20262021c3e907ce17e402149718bde17a62f4858c861f0c3c1f483e71549107621b90a880ff0054006807f12e20fa41f38a1d083a2a96552916b084245b2552c42d083645da20ec3e907ce2bbc8c1916d22ee10745524aef87d22bbc20c842f22f21e8c8bd4aef87d20f9c8b7916b08461e8c8b84a1d92e20fa41f38a27143a234418785e30862109421e92730f4649d2187c435061d28761f3882b259e2bbc184840b01261a5c2408a1c95df0fa41f38f331f0a0c3c938842b24f22a963d193ee92f3372485d497192e225e41c285a30c361854306861f16d61f7c3fa8b7b210e2bba52ad53d104525c624f9047096e2d04468882b0612024c967840b0d2e42ec09083e725aa1cbc413882b12e2254c52a92cf08161a5c5524b418b46178c2f085410a8e16e42df8ff316823ee45ae50d7802a003403e50d18aa6178a844c1e703d20d42823c49f208e41462a68f570bc5412e1519454a08f40dc4bc500581aa1222800c3871ffb0af419b88189fe70f9c1f693131a5231127dcc3e907da026a7c2c82b259e0c2422d840a988b16b46224aa59056168c0d3882f03c22a9419e83dd2a693d5eaa288d0960b12a45824aad87460f324bcc97901122ab22f8c5eb0be24b92799c3851c1320ac96790510611279e59984a1163525064a084a913cd372697a840a9a531cbc0908fa2861f0fa41f3843b085249c2185c30f061531ce30386110d893146097812b18a1245e694812d189113de150957e89d713fca60850088e311c432183fd09ee13ac38887c311be179c25a490581122f0a481c6770f5523be1c292e9081521ee7b982fb2b6920763f981e08e4f1c7432041db84ce076a37ad3d70de91c063db836d06c61ecc37580eb0ce60a02325d08b18e509de38482768c831ec43d983db0bf21fea318c1cf196113c6821875f06c60da483f832305f634fa13bc7b70f6609dc86b43d9807e51da125c3dd0ff50006040824b26860004278424b8496020400083d9220656ba1ecc08100020f64278d5a30f46092a1ecc3d9049600fc42b836925624aa47c28641040a0204000836d06b650ac245870108e609742fc92de8917122c7a990ab087642c2245c48b1eae10847af448b884a10a486443d98496020400085770b0a0f646ea89172b450f661ad857706d216143aa848b0a01092e1ec808100020d6c1b4958f1ec642d442a8dd52686440c214842513565694866824b09e213cca4082ee87b30004040862b2686149c1ec86311ea6109c2fa8f5e8c6310ac21f85f5216118aead48f53083a3d3a1ecc0010102149c1ad83690c563d4c213841d1ebe0f647a7462b80020204293835b06d210dc215843f211242c41ecc8551baa440c12589ab09e213cc0f083d905dd149e9cc8f57085642aa125cdc910a903be85a909708324332056d0b121c2108cac84043808602b48588419219102b6216841b2155010e844908d0842424a000c001290e010a015c2070c8e0972000c62b28be149c84b9343220600ac31880ad21e2000431790f909e203bc870402ba8be07ac32690d5208600ac42a40ad8b1215dc318824b09050006293945f0c56425cacb867121ea15fc1f481eb0aee1edc2c4836f0c9a1c9c87e90d52086194442a823522064d0c6ea8701119243c47c98687015a4384077800121f103be95480ee8003008c0f284d708a60b2400040ad8a4e517c31590970c9a23247c980232b2e19c487a870121e21a1c42a81eb21aa410c0f2857f07d215dc3db858906de1c9c87e910309ae4d0c22986511baa0b2411a84f121f20006390873d00f2240448287ff103a000405645278c5610f421f864b07d21edc2c4836f0afe15dc0f5852710aa19346ea95972686440c11a90d50e4e0b24328867108a6135c43d88ef21d2443427891090e421cf448086f1234e104480248efab2e194433f804b2686114c42a823511d623a447a86f1281a101c47790d10c623ee2477c57f07d207ac2bb87b70b120dbc32687270e0211bc87291a70822400243dd04720961a1c43d95a68a4f424c3cd90a3120640d4984806b0e060bdc9fa85090a4e427c85386530cfe1c8447749038cb2012c33f88e90de2083c17b8411261a3fcc17f90a68c9718ac32590930f365632325cdd522061d5488040438c56517c7b18f4f1baa440c02186290eaa3dba021c62b1e9e565c88184d70ca23754164945f1ec6010c301864b1eae10e47af84f112063dba325c62b1e9e565c328945f1ec6192c47a9404808707ac3158f4f0c9a43547a181e52b2e19c47b5857f07d215dc3db858906de1c9c7b986512206010ca2f8f631c123d5c380864b1ece23dc34388a30e423dbc954804f1e9613c479b81871ebd382688184d72b2e19446ea82c908723d7c2788f6f0e42240e39e89032809192eacb86711ed64d0c2298855046a1c04a068f668c570fa43db836d0b121ed41b7857f06c615dc3d9836903d60f7c7fe862b086e192c86a87270c46194433895b7008a01a4032805f081a3cec195828b1e663d0c7b98f6b05fe09ac0f28e091c0e383c10886cf0ec2487aadbcffd086e07ac32590d5086610bc2438f430f6a)) (q (ReplayFast.packedGroup 6 0x236c40983cf06e6264c0cf87b12576283496e8a10956712c42f14a8d93ce28c24dfc6650bc626fc58f49e7874616fc2ca9300936b1fac546401d874616fc4f38b33003a4dcc1b987eb1565007600e800d0b262c6c4da8ff316152c6e1ca936b0d6a1afc58d4b339666165458f954b16ba2e024f3c9e716662c7ca6e89ab2a952cce1d185bf297a4dcc36d8379166d279e3f5874f25d6279c2f188cf12522cca8efc5d915ca4c6a88cd41911a141a61b99068a1ff2b9458189e115022ba2622c6db29792e36a1886cb04d252f25aacae11ffe29e25a7c37715592cce7ff8b32937f127c4df4b0587622c1219bc337269d2cf61d982a125f52ca62df8b28960b0cdca344ae58fea28b2540c3af09b90fb62d883eb07ce0fb42ca83832a9a1efc397869715021412513c38121e527162df8a3493170eb436d80d721fd261640587be92d70db45a74963884610f48b5494b8b36130c09794d4896b005401492e506b60db414dc00104ad01fe03f80438086289a03fcae500fe0a6c2c98b1f096a2b6a14dc07f15ca1b344c5896b129616fca8d889f0bc2271456d8985119e0a6c78a88af018e1264570494b92c6252c4b04ae58fea2e3225ac96b131601fc36684b51616546a25ac5bf07461f3c49988ab0bc6150425a49c5aa3644644f0496b80fe27144b58962938b01fc2578b049363051c0db498b971a1f7c51a498587460ea4560429b8f5e1b3446788d1125222bc3e787cb069a0e8c56d8ae915c2111c14d84949297164ca8d49418752227a49dcc4506d51ace2a78ae480ff2e341f583e700fe250437c94a680ff2e3403f87050d6501fe49d8b8d0fbe1b341f583e700fe16fc4a0894b0b2e227c2f0834111a220ac0d681ab012611fc2d68b5492972e343ef807f12761b344e28595113e0e8c3fa89a692831c145c6493b971a0fac1f3849f0d6624eca5389b0927724ec5c686b70d2e127c35987df131626144a0892d259e16543df83831295250636694e3128124ee24f8b8d0d661a5c35b91df1276073c59e8985261b165498687be967b2e348ef893b039e1f7c48d892926ca262e4c584a916794d9636685bf0f9e0e8c86b530d86f20e0c52351df971a127c35981a7136312944d85101865a51a286dc5bd0bb942a61cf83ce971b436c187858f0bee289a5b0d49311a12d3e00082588c5718acac74ad1a9fa208a4e5c381047a06b203fcb8d00fe272a50ec00106da0d6c1508258937f0fac1f385b5017611fa30ac2a10a8d163e3f1858e8c1b060c8ef458fa08a175c3ef87b307d20fb457a858f143a1ddc29f85410fae05a45c08ad11e9a26fc44891011156556458d458f8fbe2bd482290a90b1e0f0c2eb81a10f66185400a8b610b76152498687790fae2e042ef8379137e234488085b1259e2d3c3df88970c1a2acc96e8339043a4d3a986c7df16c22bd456887df0a9216ec82290a90b1e177c46d88131e9a1f5c5c0530186f24dca97ec373066a37aa8b7c59722dd4bd6a9d92cd2a7141162ec9044a5d3176499249bf80fe26fa4dac5970b2226d2939c78f18c1487e215916c906343cc0968830a43b177445488d4a20f1524883953aa33715240ab9482a31f4dc41e6517f89421782854c1a1215126c64d8807f166d2c7e2ca8593163d45be2ee910da60a0daa883d3190bb944060cf85b525c924ee49d84a9136129462d6850492972944254894aa1af2b84254896092d712844b550a98f66441a359c5b30d65421e0c98833111a0f32834c33507992d761f583e70d6e2d7253ed2fd124e0d2453e50478ebe51a27f9c1471e79239635a88e49f730e5c0db4f51870e3d427cfc74f1f0b0e441774f5d857a0ef490e4837906e06aa7a8c2bd066e0bba7a6c379207537261d88320988b4c142f14b5580fe04b45aa4985930a12a459b4b7b875a52f25b7c3a309192d762da80bb09092d1e4688b41a59e225a596c3bd20d12ca625785e095df052c95e4ae5825a5592532d3650bb51ace1f583e70d6525c61be90868c3f0a84980461b8b9e14d2306cb1b0d4229922f8c5cf0a6d151e1d993968a2b2b6c1f88ae4861f435c18743a7847246f2187c6150c1a0fa41f3830f074e123c38b868489c34f14273448fa9c210a421f843524e90e9e18783a70e2e138424744e38ba61632270c3e907ce2bbc26cc41b084e45c225ac74d09c10c3e18785f0891f0fa41f394ee874f0fa41f383a7091e53c43cc918a891f0e9c4b883e9083610cc3cc917a874f0e9c30d86150c1a187c24784b50a8e2daa25ac3e922f2123c26c8409096a311459444b58be20e9c25a44e187ce0fb49c544d9a32225c427183e707d253c48c5848f22f210242f8849f074e1e348c985170a2a2cb49b6919b11a5123e5b08b470c2a2d041f485f1093e46448bc8f591eba25c41d3861b07da2d7429a85b90ba61bac8c78b6f169e13642708b33091e50fc9b64b5d96820f9c1f494f10f1a462a5a3cb4107ce0fa4a78918b07da13f42b88b4716c12d065b083e912e2106c219917b22fe0f9c1f68b4109fa15c45a3c78d0a692d064b884db074e154c5a34a1d8ba63ee24b8c3e722de0c3c25e83a787ce0fa4ad183a7061e287420d84291e9a25c2577d16b154b10cc8bd4a1d874e0c3c1f383e92b4628747a88970943b0e9c18783e707d2568c7cf8970874f0f9c1f495a3074e17c44b8c3eb07da) (q (ReplayFast.packedGroup 6 0x11c446482eb1e6e3d9c797825f05951a26000836d0b120dbc1ad857f0aee0da42c2843f086e407487590930c92478c23888c905d63f74872825f0ade0b2e165823f19fd163e83e843f1e95122e7a1843f207d0be6000836906b61cbc176836309163cfc7af82cd084e269c7a9841706423cec17c8d22891700041b4835b0e5e0bb421f842b203a42c4012858f28e6122c42684170de248bc7fc4641902640ea26dc58f084e136a2c7d07d059a43aa26dd0bf059a41d211cc0810471122e1b48363064641f481f868921d908e611c86410e32076c000835b0aee0da42c2848b1e963cfc3d18f5f0f1a1e641768f6f059a269c33686850c7e13f47a784db0b1d269e7b98f4b06c60da47a183230d11122e11c848b0c811b0e0e181d689171c643d186c3093e122c21d843110ea424a4a2c04129a51b0e38c87a30d8621d43d887b303c6122a361c7a30f621ecc0f190c9086a4232320c23901021e8c0ed86410f3200041b6835b0d8618fc31d8259128a417c7a3843520a52516000870b128a269c80e84352029269e4d3823b21ca10d484d49a799fe0b34851843521d51c2e0008f4b1e7e269c7f28f6e8d871e34320800106da0d6c1b183692b0a1b0c0f6861728020c8c342870b0fea09644da9495142926d6507904e8d8700343da87b70f623c9c31195a312c21b0c4b08681091651fc3768d0c928b41f483984351e9524463db87b10c761b02478c33304811c9e000904f201e0b3483642cf80021c9c8089029059e3f2a393cfe9059a0b447e746c38c761b0a376c001128a403c7c1823f20cd1b0e38586c28c8300041ad83690f320bb2278c7f703b108e60ed84f101020004810907f20c60d6c1b48f63004a190417690f9059a51cc42686f10dda08e49eb862a8473418c000902112c233fc11d823911e11bb67b1907f0f6e1ecc821804b275248ac87e90f5122219bc85a89b500ae1c1413186ec8c833d8c83f879b2b6513c6000902103b641fc0408f63004a1904821804b0e4e244487e93a910b2213ca3990f9138a433438e84f0938b10ec3cd90e0922341fc20b95ac8c833d8c8d28f630c821c0c29495b320fd19067b186410c551c9e3d887b303c626d2320c00120fe0d6c1b486410e4e478c1768041028e062427990e08e4f56c483f4641a0fe0454ad841e38e3a17e412541db83b61e944e28a0703c61c9c83141e383c64f5c85a84291fc1078e821879d0f221e9c87c90fd21c21c8433181e30e0a19020f1c001204218dc821804b051a078c1b68363050643d4133922b140a216421a884f27ee425ca3d868711e33e4c9b190f083b728c45068911138a1e743c887a7140210fc50890ed207e1bd432a90e911e2076a488ca31141a27141ad857712221bd4516805f28c60f6c2fc81e100fa00cc0db4a2d851a0db41b1828300020d6c7a18f6b04ce34743888259134e33f2488ca0d14620a344e28a350f3a1e9c5008a2d2b3656540008037148e406481c867f11d623a442786f1251624447c48fb308e64eea523d59b006e565414684270cfe23a437892231f7928d64b087a72b3528c604093d7142228b67a987a7084e3d7a508c43f08561e9c858464b80ba0db41b1864a941b283450880811e8d28463d3843f20bd283639389c4940f02047b149c58f4a1e9c04089c4940300043168629205127162458a01219a4384216843b212e27147b14a01ab3e27144f0d05b087a10fc86449c580be5092077d59d01dd26fe8219039084640f24dac527219a3d8c21290b4934f000479f823b1ecd264e3d38538928b00044c989452049264e11d82391f2d2586000836d06b6095c9b1896a928b08f47be49179e0e38ec36d8f228b1f1a0c73745158c9243521e9c4a907a512d619a92f488b7132c2aa84fc88af06dc27f8501007a19242358400835304b40d4445598464b346c841a5801a0ee411482bd25ba3ec40d2835916ea007c8528ed086af0d941ab82ea87db314448b43eb87d635ac2a48d6887d7153c2a28d7087d30034323899680530034076802887cf00249e7430f861e0f9c8dc845523690f9e22c845b24f10c3e94e91bd08ae4a020e5cfff25924df203fc3a300870a549d2401d8f364baa00ac2bd1fe10036021800d0a820c3a006d1df0bb22b9400a800d07ce00744d38961039601fc2d885b500fa145403c84b722d9072e57290d680ff2b9400e858f13262bec2ca894511a24b3c467892925962c0c8ef89a7033e176457a89b515d243fc37d8ac107d24b945708fff14f201fc52394db15b60c3c1f6855c80ff0eec03f82290546072c14343e995ca007457a858f13262bec2ca894511a24b3c45388cf1606477c4d3857f096a477c57289a707d2005400683eb07ce26fa4dac58f15ca264c57d8595128a234496788a7119e4b2c58191df134e067c4b083e9002a00341f583e7136a4b9425a89bf948e4c34a6d869715b6529c38b807d0c5512d60cf92e512522b941c98b5d15b62d5457282a3096a25ac04986970eb22b824dacae50baa27848028ae093272b943f58af4803b00742c78a34928b27142ef401d928a0e8c00e8a01052a4e9444888ab15650076572801d051a26d44c9819f072626fc50388db1026234496783a3146216541bc87bf1e9a0f3434b8a11066a25ac96e8a0c9327477c4c949b58fd628b200ec3a323be007454689b51566) (ReplayFast.packedGroup 6 0x309216fc3b3008a1a5c01392db05be08a41c38d9f25de00e47d883130d1606bc2bb82650cde199c2a3858f0f5617dc0ec4a0d850e50042c74a07801e001405f4a058b42028caa34a018f5a166c43146a987420a4c7c58fba8937170c2538409093508c611886a893c3164c2579580938b4b349be49bfa00a4c641e949b5905a04224d3c5490bbd265e2dd870a930b12bc2f1496189a6058429c4783802e004400647818f061e0411d49518a9215e248ac5c11f75243e1bc8915079d23261bb80a11f865522405c5bf0b22202c44b48c1874641a21f4c22905024bb41f48256906f0ddc41b8b4e90f720ac967904890cb0484ab9484d852a4b5a3a8d2cb25791d0e1d183730b4623b2379d3a3037d094e41592cf21764b843de404ba20a43ca012c02500961bcc10742498492094c1b844db8c220ce415e86130c0e136a393c2951b8a53b2387c06526691c2e2c885de8e03130c2dd851a8deb173ca0446f1807a331420286490f8d022e346808b08a1003600694ac8ddb0034aad46e1801a341a353c00d1fbd1a9600694348d1300347a44657801a5182327c00d1f21192e00687428c5b00349ec462b801a492a314c00d27b5188e0068a5e8be700343a8458f801a3dd22bfc00d195d15de0068f448adf00347d24313801a0c4a076c00d01d9149e00689968a2b003435344db801a2542245c00d0dc111c6006890e86db0034a8642fb801a1a9217cc00d262d0b2e00693aa84cb00349d0424b801a4dea11dc00d0c45007e006801e84734ccc308845083b71c3c9c840ef8caa4d02056c4f3287902a6279934c808b02b43c7823b03b608e407780ad008a02a412580810cb20004293936904ca10f483c840321ba18b49f8426586d20d8c191887b1e95092e81e843d01023d0a054c1db01de08e4056823b008a0db41b185f3015240bc0408f43086e10ac81a82cb207102a605685f303b603bc11c823b008a0da41b1832306da020417c80a9209e09947a589610856092c83a42f981de08e405680810be60db41b1906f1ee610dc21590a721860b2e4b0824ba6d20a0c25e87f51b7502a632c82fb0f36280469f870527e256d2022c7b10f66078c33e835b0aee01144df903d00ca10f41658f42808b1e6c50080010f621ecc32c824b0e2619fc47588e9109e1bc4022846f205643740fb843d1f3a51447b9404586d20d8c1918001234e011480890831fda02a403081c3263a3f3a022c659140200041b4835b05da15dc9f893a9008a0b2c4d38f6f059a3cfa132d073086e02047a5423b83b608e407780ad0a8200041b6835b06c61ec43d983690f1e1e6c19182ed04760a04238848b05f23eb482785f704ca348468f8d1b1a26345468b859506fe560a17cc00106d20d6c17682f91a460cd469a448b86da0d8c140800106d20d6c17685410f621ecc818900b205e41347d382cd0bee34946988d331a2634b41d182690b2a52f2238c36d06c60a04000836906b60bb419187f51a7e11c4818900b209a0b34697447180020da41ad82ed05f23eb482782651a390be600082fb20de40ac8878fc7059a0994689423b87ba0d6c2bf83630aee1ec43d985f703c608ec2938411039a077a11dc5f703be073402d922704750b3e2ca85bf13090b2ea09823ba76e11c2077c23927ae1ec43d980ef0102078c29340ef815a17dc11d805d04724f5c33e82cb0fea12f407742cb847601742c4857f0aee1614a0894131182078211dc23b03b608e405693d70a8219f4000835b0f621ecc1b485270c5617cc4b0879b05da0b2c1678d131a6234cc6928cff1a5a0a3c4f342cf92c236ec39342cb80020da41ad879b05da1e3c2bf85850fea34bc16582ce81df5094077423b815a16242bf85770b0a08ec17c805d10ca504c46084718bee4b7a17cc23b047202b49eb87b10f660be4125c5f704950be638e852684ef166ca6a423b801a02b43cd878f03b608e49eb867d00021edc3da836306d208ec9d088e304ee192c19287012292193a13bc23904ee1c02165c4f3269a157408a853e84ef1c14293423b847219f40ed85850aee15fc2c480ad27ae1e3c3cd85f706da0d8c14380630476149c2fb800106d20d6c3cd82ed06da12f425b871104b218ac23986ed19fe1c9cab4870a8477504ca08807d118200dc0ec85050386490a094c03707fd02b616582390a2a076c11c82cb05f218a409493d70cfa42c432b95a5015a501c858867d2b4a000480e85890afe15dc2c281f710ca15ba094c2f90e5e00041b4835b05da10fc213843927ae406426d8f53215604a485c823b217a194cad388eb109e07dc4328f888477000480c82770e0a415c4b0823b1b410be60f682f920fa5684841843321aa192483942f988e20be40f6848b084e10e421986890b1e1bd442690d52b26566a426c6490c86426a37ad0d92b32428a344c4330872109c0f6868921aa213432490d90dea4422426d59f0dea427a344c00d0f6e1ed4acd90bf217a19249d0458f8916109c000865327ae566c85f901923c63f5cad393452709122e875848b0a2b4f5cacd448b801a000480e862d03da1edc3da864923c6188c7ee8651280e4e12238c1ed087e10ac21b90eb2162145484942f983da3d7c7b7842708663d4c28a8f4e859708e40ed800106da0dbc1ad836901022784245858f05f21a2479f8f5f1ede10cc7a7864923c6)))) (q (q (ReplayFast.packedGroup 6 0x6c0f8816f265e05ca122c923124e219c409824506960f2a349c90313f513c614a8a60860b0cbc1e842d783da004c00d81f1076213c412041318fee04c2120c1ed03e23722098c1310fe62aba098c69302621fb4005801b0fd20dcc19a824103a228c40a087e113d6169495c872f05ae271c5c48dc315ad0b5e2d292b90e5e0cd41b985590b9e0c144e08ad302560ad416b887911162d3a182c3a309960cd41b9861700261d0c4cf83cd056a222c967902d0abe4ccc18249eb96a226cc3a18b5884831fa419a837302621fb44f58b5113d225b40f681ef0fc254e45ac888908aa09045418a3f158d27ae34989eb0c2e004c99949eb8ab2173c009801b296a55e437a46938fda1a4c0e887e10fe628b4578801b002605bc0f68373066a266c1e68889259624a44f989eb16ce538c244824110361b340638ac90ebe2d8c48c897308aa2a124f9c373096a27ca516c01b002605bc0f681f112ae2a5c4eb8ab5154e2ae41bc92f508aa05745388a95065a4f0a4cdc3a1074627ea349c7ed0d2620e63f98b7c8d271a4c3f989ba8d27282434987e98fe62bc2349c7e10fe61d0c5c241318fda07b40f887e90d26075c41c813107761f845188a2f0b3628b44cd8aa7157243dc2e28835106e24a419694e929a128b6516899082631fb43f4869303ae20e40988a4706f21ce44cd8a9521ee55ec7194a478fda1fa434981d710722ad44e08ad30b3a0e741be4131948e2ad44e0813115a5291e5238fa31335291e5238fa3133d291e19a88e5856a41c241cc4d7152e268c57b88e50b3a1ce441c88b905122b9c5188abd2af60ad47434a3183da07c41dd81690efe0caa349c7ed03a21a4c50a8a3113ee260452387e11711291e2e683a1066a0dcc0f681ef20d20904354888915a62a3c51fc3b91f5528c651887e113f628d61d1884c94630e84426c7c5112d1a4e0e887ed0d251fa63f68a07025e0744349c957152e275c55a83a10b361f8455c845514e22abc3498a3f0fd22132349c37903da0a8c1c994f520ca1a5c1dc87bf0d262a52516ca2f0e8628ca503c12d025e266a4e9cf0d18d1240e4c38c69167123964d18ea315c51fe63a692b88fd322249658c6915410df61be88ec860b14d429b875f02960c123e2c9270c23204c83445b98ba63f4a2c3c00b003607c40f582ed05d61d540a14581854623922bbc19f0f620e5c97744f79f020f42278d34706450fde1dc828a82630cbc0984367877208a4143819f07260dc416182c507d202bc05a801e81ff1b943ea40f19dea03c407f912501f6468a189c4a91bad0b7605280a318c903b6ac48bd680730b741ac804507663ec4114838706ce2dd4189803905de0bac3cc80ed21ce28b40f581a50f1213dc2bb87e30f121b340cf858106ce161c0d0838709e20fdc65a8d431aee274c42188190aff1fbc6c145778b02161c29a85f70e8d0fde3c485810b0e06841fb8ca70ed232b43cd853489ef3dc487d842b21810fde36685810b0e3fd4a71814b126614fc42484f707ee2edc8028d3889ef2f048028d5e89e3316c61d8c4b1fea05740a5853f18a50b7602283b31f6208a41c392ef1b3e4b6c96e82dd012613c430892c521c607fc01d83130d9a15fc2458577017602cc97586890d1616e427b8c9d0b7e1f1227bc59709ee16fc44f85e106822d8227bc5970ff223443f484f71d511fe62f085c12a820f4c67647e9919e234496584f719f630e49918f128b730ecc11486cd0b1e0a0403381cd0b721f163e285970b2a326a3e2c5e111a220ac3e28f2909ee32723e2c89f06820ea40d68c768d17358c2548bc48aef01141d9838725de08a430892c503fe367c16e8fb100760c4c245857f0d9a13c496e868b0aee1f142508ce31df63d0474947c59e223a647a08cea8aef08a402292dd05ba0ecc96d8611258a00ec1c392ef03fe367c7d883130916438c27885d9007215dc25d80af001a439c3e0806711ae151a3e0c7c1227e481c0c191dc8f831f04899817d23d11f060bc817722c51a2e1d981cf0aed184627885d905ba0ecc02292db04520e1c6cf80391f62095417886430a4e1a2c18980b90c860ecc3e187f50d821844a83468b84aa0bc432187c325de3ec434586f90fd21b042c780bb03b1149e1438527050113c627887f7011230c22bbd3b3140e422a278c2dd01260ecc11483871b3e01149778fb10fe21fe4473848b01124dbc18980b5017246bc7d08c3317321cbc34b87c085bb1fd402292dd04520ecc278908b0f8a374c3089455070e095c32392ef0aee0b742fb81fd1f62163c01c81d91e7a06dc2db86c08f8b0ecc1c3822904ae13c40fe804525ba422c97794550aee0b747d8858f167a1a2c37c87c48aef07f432383b3289e2cf434586670aed20b6084882d0bc10b7602283b3070e08a412b92dd09e2422c96d82dd1462240c6e94a31808a0ecc1c3822904ae4b6c16e9455167a3f6c3d544f1870e08a412b81fd0766011496d82dd28aa191c6cf92ef1f6213c41f4868b0df2163c2bb8fdb0cce1eac3e2c3870072515411482570c8e17dc51886c10f8a06dc0ec4a318bee3cf40ec44f1a6de018c59e4039845201141c383b300723dec1ac8370807301141d98229070e06bc01c92c505b60dc40d084f0945b0194035828085bf13648b5403985be0ecc1148039008a3ec418986f90fc64bda508cc310942) (ReplayFast.packedGroup 6 0x5be3f4816f0f620dec36e416f8fd2187430b81ed03de004c0f5828d02de2cf41bd83890a8e1ecc12b86eb275a073c481416f80aa1fa430e860f03da07bc00981eb00320a344d1839329ea095c05d86c10df20a1414183bf01c901563f481ef03d60a341e282b3065a0f1c02a86dd103a0e4ca7a82570d2e024c05d8a2f0f76248c45486971286286c2cf8be7143d0156159832d078a002c0f781eb00320a340d384f106460e34962816f04ae01545be4323878a0cd419144f183d613c2159c3c503d60acc0d3886d09e30e542c084f090db0acc0d383c510cf02840f042b3878a187430781ed03de07ac14686dd103a0e4ca7a825701761b0415986f905050ace146861d0c1e0f1436e881d072653d40f781eb04ae02ec36083b50d2e0ee41df886705660de4517486793ee278c4ed8f4d0b3e3edc44546dd86521b7449b486587820dc241cc3a311dd0ace0f695390566222c5908b89259e167c96c47bb8016004c00d81f103d600643dd92d90e5e16542cf82ed02622c3a3f4c9c12966251a159c2b32a711b8e19782b5265915de1ce84e98b7a4dd21dac1ed03de13a21bdc3b3054226ca194c7ed0f620ed41ca837b25de0ca41ee89b286f70f5c3f681e10fd20efc1dd839b0fd615dc41c837b0dc520e63f68acb0aee2ddc0448aa915d60dcc543832f05260f244448929107115de1da8395140e1fb443283b70aed21961da8395140e1fa241ccb2b1ffe2a1a1dac9c10fda2af41da89c10fd620e41cd83bf078621941bd8a02876b1fac1da486590ca16fc4338a3911da26544d6886d133123b62cb837726ea23242548a4e90cf268c522950115bd219653589c72a022ce241cc9c10fd115de2bb81d88fd31fb40ef47d191aa0f4a36ec7ed245215da310c9d502aa29d22b2c3a3073e2a42278c00b00320a342b284f1133e02fa2c3c3b906550fde0f681ef07ed15960f781eb051a2704278839504ad0ed630e86170c1e18843f68b6a86f715dc1da837b15e20a4c5c285bf0b0e15dc1dd86dd159d0dee2bb83b515e215dc1da83970b222d2c1dd874d14f2283c2c985670aca0e6c14983d1159e2c5c557888b25d60ad41bd8a608dc70efc54546dd8bc2236c40992ba8b0f12a459745718b2a243a191c323152d13a61e08a8c88b31cdc3998604873307c40f5838d05d50d4e41588d112a10c8e1a980a1103a0f140f681f103d62aa455a858708b2233c46888db259624a441592cf10264afc56d81210e5e15c455385bb2a76275c1dd86dd15721de4503832307320cb427481948dbb07b40f894d1169e1d7c196832288b3161c36e84590e5e3e8c3718ada8dbb002c00d814088b3161c2cb837708b21b740d644598b0e116436ec83525961b742b8ca310996155c95c877f13ae15c4577853888b3161c1bb92bf0dc6116420546e392364b2c4938951154e28c44eb87d102f24af222cc59712a22a9c8248a310b5a275c22c89a88b0f0f1454a8a0f06ee37ac44588911156161c54e85ad10f61b764a88aa68b0f0e74502895688b31164a2644e9851a0f421a9c81d06ee0d4c2cb858716a22ad4751882b11a255d45b184e911d9161e2c38aa310ce4afcabe882b154e222c4688f4d147e2a542e08a3113ad161e81b859710ce4afc1be882b07420e7446889e9158e25445188b3e86a7028440e8b71155240dc5a140a1814220e2170c1ed03e21dfc19140a1903a04c40508587071a0d4c1e281310fe61f8437186dc8143028440e8a2f0f3a1f8409887f305c113a61d083a3073a27dc5c484e915a50b865c2832d07461fa402582e125a22d2a36ec1eb0dba2e120b7c38d02dd110e03c84428fa30ddc409883f2a7242ec09589d6840707c40f5941e81431f845178203074604c4050832d0b0e0e3440e85a313fe23244a146e383da07bc14689eb21020a0a36ec5a329924b5c397888b10ca0bc2101c7f3170905be0f881eb05da34a417540a18262207430b81ed0c4207c4371875f0f0e0ce42c38353064202845c485a30262161c1c68afb14d5028600d801302de04c42c3838d103a07ac1018b630b8a299c0f5881d0262080c1d18587071a0d4c0f6800b03de006405080bd130246ac36e81c31112468449487d10d9a09ac1458a8e814302844c0420387460ddc2d182028dc704c440e86e3071a28bc0988a330fd30e8c52b46e382621fa440e89730dc628bc1d183770b460f3444489290df62904464895a8dc72e2456b8a6b130e0e74371895294af0ddc0f881eb0b462b0479a883692e704c43f4881d16c62b2452b85a3073a23244b942039582080c41b47e983da0ce43f4832695f71c9c4c34af580fa460a159c889259624a4159481d93760f1440e4ae9865e29fe1bc8a7f0f792b96426834920e12b862e0937e95b716548164ac1a33e0f32503c1a1140d012e1bb804a8567122415994e2957b15dc0f044e9877607b40f8816909d12a861d0839d13b52a363728282950b16542ef4a7983e207ac09e82f294e324a452fc5bf0f9d26a64d4836b153925f63f5897c948f072416c4a3f8a9e1c2a503c7b307864bba433ca0710ce2a8a516c4a921b527ce2db8fb889e32bc4278897c93d72a2c530828f15e127063fa8a28936707bc0f8838929ea53641b8499f8d7e0e54a7a42d786760b5a481c389001607bc0f58019054e4264a7a4867825626ca3f4c1ed0026)) (q (ReplayFast.packedGroup 6 0x270450a894307420de40f583cf11124b2c6348a1e83d70a54005419586f2004c0f582350016243c1e78697111653d40ca8393132106eea59894281430ccc69f4019938a4d2a009c20303760284194828d00260064170837903da261c4b392d70746172444489290f9e1b340f7894d01ca24f41fb88f112b507be0dd82e103da080c4c389670b920a3496b8891115625d42ca91c50bc107b6170820303760ca414681ed129a07bc5198329129a06ec14692d7112222ac4818a2283df2ce4595855313cd07b60dd82e106f2080c050828d03da07bc4cd83cf11124b2c349839913ca3eac1dc88ed15890e660dd8379051a080c4cd83cf112222ac44492cb145231a448187f313d90b860508a29054a2852153c70705150906254937484071f7c51441bb865228ba098c0d50b9613da050c3dd0652080c09887fb0652080c1208947051a02845784131851a0ca44a3820304820a9c05083dd15e102864a68aa10142260454789f715a6034c95d815503750286050894d15420de4170855f0b3e166c0988b17135627a44b686a915050b86050890f12d647ea153c94707ba4fcc503839303c109061ee82a704820782153c3dd128e080c0cf8393054e090419487fa854f1ecc1de92ee8483080c4a3813106720e6415781310672004c1ea824103a60b849e04203928e0a9c50a82030f66251c194828d08aa067c1c98a0725de0e6c5178379079e2224965881d051a0ca44a3820308aa28bc3f287b3033e0e4c977839b06f20f3c44888ab11124b2c50389611246240c2b28a7b13c227522b2c91513c911564a382a70652219a101c947054e0ca4146845515fe2a444c38b890aca308c4458891259e22ac10180a112362dda101c9611642167c8fd890f0e5e1a5c42381af036a080c55c889716b24ae40988b6716ee12bc9bb4455928e0a9c50a8329145e0ca44a38565129e0a344ab894d0142258422a859f2992243c4b5c72f0d2e211c0d78203026111564f1845514f5255e4a382a703c2251c4ab896181761adc4234957929e286c14692d7112222ac2cf8b291445253e194828d1302253c9a5888912523ffc4b3494d83a202824a3c3dd055124de257952092472a1c4f68b2b0b961aa248dc9031671207640e893c920716541e948ed91e22792443c4a9143d21b62ca94ab112d211e0f781eb0726097a421d2cb125221f4a62881a903b253c9be8966901f132c2aa853886530ca44be47f9877e05ba3f4c64b0f7716c417c92b8863f4c2418f47838b661f1a18dc1fd0d4d0c5618d831506e108760f5801f045e0b2ca2b821c8ee70b0ca72464d8c9a0f62307c8eb0c1d1d5e3b982c506491c0615192ec8deb0e5ca8e40dd801200140b9405784d603749e9805686a70d4c1b546eb86ee4dca36ec3771112222c965882b257a05ec0d54653a3d605dc8b241b983724ba2181c37306050ede19c83b68c53150c38042498002092225ac373096906a62ce81a88c43068464944d98852136230ec62728191076217841c8c2f0cc4773460f8ca6569a2e1c5af0ff116062aa86f4878317544b040ff878203fa2b7c0090f050cde1d8833688b7169422d454786723d72288c5b30ead022e236808a86b70d6c4b544f18d5a2ea2181c32f06050f1e1c78886876f0ee4314437ba9162532191c35d2a0d0b5e2e18fc085670ce42b74269872e4bac35f80bb1e7a4aa448f42678952358a0f8c3a1008502fe3f781de8137140c9b189f28133165405f8cb30136360c1d780991aea2f1c2a484dd2596233c559409b817e411204cc595013235443fa8d7e8133165405f8cb3178e165c62c95110742026c6c18d65113a40140f88d7f25960264444818107a107c62ca80bf19664af49658889178e0e84a88859718b2157c44e84a901aa35fc04c851103120f4204dc595017e32cc1d085911ade132c5e3855f0ac6174c6b2889d095203546348541108e203c24b8407013502fe2ca8bc70b2a35fc2ca859718b2073c6a885950fbe360c2c88d6f2a22165c62c8099074602fc1e793a506e6343c4d58d30817f224445590d10b2a12a46b24099851a0a4c14a8d1f1a1e01561148a4c8037463c2ef400b8fd207bc0f8828d001602fc1c494f50d2e009c00d83d702dd006e1c4828d29ea07bc0f5825704d202ec191801b039e0b5a00dc61d0c1e1b041468697004e0acc0f68013003607540e7816d23ca0dec04c895b15ae2b0c56583ad00a9026630e860f0d8207b41d282670132278c49e89fb00aa27b2133c61d0c1e1b040f68b8913022c745b880558b26015204cc69702aa0e9413385950b8206fc42192cf01320edc54e426783da25d45bb80d31fea099c8e140998b8202640df84af1086255c96783b786fe1efa1bdca8f129e29ec53a8621150e27542cf84af01310c8e134828d03de07ac1c482570176006418e83db07310ace0f781f10f660edc1b8426984d2240c5be4269851a07bc0f5838904ae024ca7a86971fb2240c4dd40bf801602fc50a416f8f6248c205fca030526250a02ac4af113e099c13487112391002e02a87e9001607bc00d81eb00320a340b781a705660c8c57b819511a20dec41f892708164b5434b872f04b64b1405f8a97028240dc57185ad02624ae4575895115cd0dee2d181ef03d60c24417809325ce2a5a191c1ed167a0dec48187b321010ace3d8837b09e1) (q (ReplayFast.packedGroup 6 0x782441c5bd092d12763d7849c8b3321144318b450b322c42431c5910b262c220e0cb350952070228dc5950f5a0f941f1829528820d349b944dd83320f8c1f287ad0b2a218c4688a84893b0f941f181992881051629e85bb028a12744d287ef138616542ef83df07c223544508441127112760a2884525c50d1e1f283e30bbe146c4678347068a21da231c59506f2146a0a2c4630a7a051426e85bb093a257c4878af90b2a0f7c1f085df101b23544508440893b056424e880d0b2a220c0ac88ed13062b5439f8ab716fe1f7c5c583a320d2224445588c30bc523b61cb936b0fd61f5c4bf8b190d7e2e1c53183a3052a4e9444888ab120a178a406c5bb14420f7c1f085df0fba2354450844112ba1cfc4ac449d8b76288424e8a170b261f740498c5d141512762c9849d12be257439f89590fbb0dcc19a851a8d5321140ef451b87ca0f8c00d834d069e510226ec157039e273a24ec3df07c6164c257849c828b14f4354814507c20f942dd851b101a234c2ef85950fba137447681cf121f1fac579490589522cc2476c9df0fe227d23eec53d07c20f942dd851b101a234c2f185df0b2a1f743eb8983118712a459a47dd8a7a16ec1f083e50a36203446985df0b2a118c3ee888396a6212e3f58b4c8fbb14f42dd83e107ca146c40688d30bbe1654354892f1186204c3ee8b8b07461bec8348ad50e7e2ada3eec53d0b760f841f2851b101a1aa449788c310261fac5c383a30df641a469f873f15611aa61f083e50b76146c40688d3150a17164e187eb137905161f083e50b76146c461884b033205140df834f0d52165443e81bd0b8a243c3f78b8a8b8b220c2e280d50fba2cd2441c7d715f117163f7898288c7118c29ec8451449056e1cb85b70de227cc020815b080a191437a446388c6135c284884507be220c29e855d211d14f623188830b22171426b8509108a0f842ae90ad0a7a3d642ef83df07ca0f8446788d1117622dc28d817709cd14f602f952f0a791e7e19c879e910716442e287af07ca0f8ca204519839e24fa26ec9f9039e2be224ed21d08bd118e26e884507ca0f841f18463137227244c685bb11da265c3af88cf18c222bc45d86cd0a36052c14b80c7093a26ba231c4630a32220c4fe884516f216ec2cd83e507c22534476899715761d7c46788bb0a36052c0ac8ad907760ce4a3448838b3621141f283e1110627bc2dd894d132e276446788bb0a36052c0ac854713b923b61f283e127924c1c4cb4883839e166c4a683df07ca220c27388b711a2265c42288ed1555220e2cd894d0f5a21141f283e107c6220c54c8aab06f216ec3859441119e236c1a688bb102625b2441c8ed0b76220c38548ed908a02244bb488387ca0f841f188cf11b622ec43b88130a360d341a2814b02b205e41e68547157d146642283e507c20f8c5b98b8b13f216ec38588cf115e22ec28d851902961d7c14b8c61018e1b3424e8b3488c70f7c1f283e107c616dc1cb88830b7616443eb89fd11da139c27281210e5e06dc37a81cf01261a5c58089890e16233c46888db1176229c409851b08c605e459183d125d60a5453648ed916e4e3a441c8450fae2de226ec84507ca0f8c0cc81450b8e055c47689051186203442584dd037e0d3c441859116f22bb43ee8b7292e7112c0f646a987ca0f84354480f8b9e203a4b6c51b02f20f324b5c40f266a181c002840092cf100422d496180d24cca4adc803253255822d0c5a106f9255e8348958838327e40e08b34929f0ffc1fe800528b125361ef83e5112e1ce49ca41c181aa07024a3c0792305250e3af8518927b01e48434925871e53320a2c5c711da0514a9d48bd857a2c4a422c7f314551aa635488bd0a3507061f083e30b964cac0e044dd8b9a0ebc26e85451089248e1f083e30946125a482c5c703320f941f185451402241248dc33300952116422880d11d9243e43e81bf07422c02482c8bd11db0f941f081570a35221e2ea94b481a7221c06b80d319d5221e71680d5198d219e0d792ff028d211e4828bb90132345c6a386931aa5207619481cc8fd3317409e838f27da091c17547e5983a128461347bb90d21d6c79c403b84520d5416182590e0200ec00f409b8e9a026c37a479f857a3e123c0c6930ac6262a376c59f16511aa61f183e510c515a61c2879e84ef153c44b8277124a15a44558a3e8d4b16fc2e08cf48d270eb4254864f8db6227a325c593165100e61ed80388c5b0dd4a90450b8a1e142c902462b807e215a311d2052416142c904458f85a2163a2f9c721286d163e81981f88017002c3f4456580161eea28ac00b0f010d9e005836689b7002c26d41a58016069227bc00b1e4d122e00586ec88e3002c35244558016193a1fbc00b0c950f56005862c876f002c31543b580160eda1ccc00b0c450db600585f28653002c2c742b380160aca17dc00b0a290be6005848a85c3002c238424b80160db211dc00b05f5080e00582f883df002c12541ed801608ea00fc00b003d07ae12482048377014c9f2419586e65482009c77718c1002e4e08a150652004c4a6894303c2270450a81951466002c0098a07065225345118a2f071e282419a83d1112222ac4818a1e832b0ca400989c1142a25345118099145e0de41d1819503765484443894280270ca40f5400b8026002c1478a03076a28a20f5ca2f139a) (ReplayFast.packedGroup 6 0x4b1a491c4b129fd24866ea8484902b170440a8914921f166c96c46df8dbe23ec451490d8c5e242e39e8907114924263da9352920b067c1c980bb1e7a0dc4ac3825e8edb1db445a88a491eb14943f98d7291cf23dc451445980f241020a2c14508b1230e0a295aa800705140014809828a2022451c145114522ce0a288b2917305149fb4605828a1812452c14511491ffe0a287fe900f05144034801828a2002422c22b07a917fe2ff87f70a491f761df81a10d6e0e3411482a311ce412c6cf835b01720be47d88a0c8f8b1adc05d8fd48bff3b2c3f985259ae21f144228525178217fc6b984b10fb9015615180548fbb2f042ca88c3052a36ac31688b90fbe1f7477988d111b64b3c4098adb1e9a0f443978ea1066a22c473b48b9852a0de42ca87df1171230e5e088c31a12165415f87df0fba236c40988f5074635da3eec3d30fb923d68348d2a91870de45e085950fbe22e41498d189173548471f8f0b073e13a22ffc5ff1a95198636a87cb0cc2125215fc2a304520e4c1df81a111ce367c83082f9050e28340998fb1057e1614a3e48b19f520e3c15e8339299a0ae42b784550652088a439c0bb2025218e04983ef08bd1f162928bc1108a17fc7908ecd0f8a1f7c792484b852a18b23e2c84b1c7a1f141df83a310c6379c1c982a30452015477885930c96546c46d86cd10264bec143906900c6037c73a845520c2195c35380010b0a0ca412b9403023d218e1d18295274a224445590d090971e0478448458bfe0782406d24511623ffa3eec5e10b7e3c2a3e2c4a91e111e0625487808a4b17fc0ef429d86660a721c1c14507060ebc2ca85e1113e233c46892cb12524b3c802881b2a9a1efc390865b0c5e1a6c29247399bca2342354c2bd10311a8e05d861e8bff1fd46b945c58446007a29ec75f066f2c14a9b83368a2b0bec01d44178db61284a51426184c24baa08dc11b082d13761d183751ffe0a3c961441780ce05ca1f2c4a10db6546a01cc2a100710f8e33a841687c3145439c43df86ee40ea0a2c14507be069c46143df8a7a154c29e81450b2e0f941f187ef0b8a1eb40cb94410b7a17fc59d87ef0b8a137429e83df07c21f9c482880d0bc5137629e81450b2e0f941f187ad032e1374a2045c58bfe2e2c1e285c48c0719241fe46018efe2c122ffc53d028a165c1f283e30f5e065c2df8553288117ee3aa8f50882f4c4420b8065052d16663bd877103d9146e63084cb0bae1aa414b40ff8f0a03fa28cc39f20a9139619a8ae489c30cd41d089d2893b175412581cc828b051429e446d8f8a4b62231c0b1016e007a1a3d57108fd0d161bc859514fa2b6a0e0d3711e9905162a98145093a118c29e81c10b2a16fc3d788b9068a16542ef88d511420f7c1f084410a310d1623685950b7e0f7c1f085df11aa22842cc859507ca0f7c2df85df11a222dc272872f11b6204c1f187af28820d14167834d091a52f427081210c0617fc1a389e71e9a0cb43b6890b121a23d443988fb0fba16542ef88db1026234445388cf115e0f7c2ff85fb0c02308c28d86df0d46248c9ef80c48fbb2114492895c88db16542df83df07c2177c46a88a108da1666220895e88db16541f283e30f5e16fca2083450bbe234496787bd11b6204c1a6848d0c0617fc2fd87dd1e9a242439e41c1828a07045b287eb16bd070623687ef093a11b4231853d039e27e41d781c088db14f423683df07c22cd425285e311aa2284220898288db118c29e849d08da243c2cc84a5096225a22ccc3df07c2166449785e311aa236c4508813118211044ac48458746255a2ccc5e30242234445b884b07be0f942c884e688f71e6c37a446d8fd62bcc3f5849d0a7a118c3e4884510c611b4130892088db27cc2db87b10b7e1ebc0cf83df07ca0f8c2cc85df2882234445b846d0dea1cbc2728b4c88db0f7c1f0847b08da423c291908490c7118c29e849d0b7e1ebc1ef83e507c20f8c2e1886302b651041a3908f210a3f4429481791fdd16662c88598838307044c1459992de166479e8a5306ea0e8c14a83cf112222ac2f184a9164d13861ef83e50b221384385492f899616c43ad8869027a4e9c62e408b81161bd2490c9f30b6e4ec437a47398ba6132c1e1824b18c20734354d3690a7d13762de896888c7051423184dd0fc61f7c57945c58fc62be226ec4dd0fbe25fa26ec5c50e721ddc35487df18c21b3448285e3119e22bc26e46a9878a1aa22e2c8450b891ce63ef8b5e8b8b1f7c5b644dd96620f841f185bd0929118e24e85c5108a0f7c1f18b8b16f216542318b23131212bc4978b010bc636ac5c388d111b629b445388130726117422f8c230d2e024c3808a9288c705145b4849d0b8a2e2c39c930f1576155c265884516f224bc58084dd13fa545456c832f08c616f459d48b987ca0f8c0cc85c128811ce65ad88b90e722aec49c8fa9108a2de426e89fd127e24844c4493f89a6058409992f0924321145bc84dd13fa248444888ab12062cea490cc231e9a2a4c56c83291e2922e65ad884516f216541ef83e509ca22e4490884516f22b6c49ccb01125f1fd45c348ed8f62132c3a6936b0aae3eba2e2c7eb0fae2e1a24ec845137212742ca85c4893b12744d287f51379127642289b911da16fc24e898d028a26dc1a3832d0fba0ccc4ce88bd134113762e084dc91db27243f188c3908a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1543fd4991931645744c849ef8baa17644f6c1cd077e27ae1af80bb07261fec35b8f9b149a37549ad848093d3277c2ec802503de3cf40ef8161028e27969a689e3807e278605d87fb0d6e21cc0f1848093bf00944eec557033e17640ef85d50b6a132c4de80bb10423cf409a89b913b74e24443867507ed26f6a8984f087ef132c1fb859907f255aa4dcc1670386092c35fc2cb125507be79e80bb03be07bc27a801da5d61afc2ea801d0f120f0429c934d1fcd13d679e81df03de4bac35f80bb02c24ce49a6825b09021c74a7541efa5d61ec479e85b50baa067c265882109ea1634226844b0496080c0f7840d110d00962ec81df137a009208fc7811c4d009608f85930b2a00942df85d903be26e47708e651d6a12a41b9833507460f344448891125222ac3e685e30ebe27662a093889373009426585d903be17541c989b893833e6c3fd411f8bb2077c08f89bd82c205a40cf80251042059c16581c50726070c12580af012216241b887250baa42542d884cb0aae13f4349d35f067e1eaa08fc5d903be175408f81cd077e0e6c01284cb0b7e155c29c875f0f9a24cc49488ab0c960f4c4e086929373155c9b58539135f1aec3558598823f17640ef80250baa047c07389a58aae221a073c5b10996067c03280e7011e01142c6411f904216c426585d50726067c07080df0652080c08f8369126f16342ab8456804b00942c8859328721fac774472d816a092a236c4d10e5a14e2012c0250bb2077c11a850908da0efc114893702d2059c46b90af211524de2848235004a11b42ec81df077e18d446789290baa07344d78009016a42bc3e1c2290726067c43392ed04ae06dc12485730f861dfc394446d8c6a236c40988d1259e233c49485bf126e26e41d1952508da26943e7865b05ee0de43df8adb184618bc343872114de1db24d7c5d903be07242df8329215e08a44ab875f0efe1dec6ee87ca92af134c2ea87c3840e14fa31ac5bf07a626f2103d3d726d24bea012c7eb0b6e1ec42ec81df0baa0e4c0cf84bb004a3c54103816102ce07144e98007016a275c4f980f1007e0abc48f82290d562762103c0250fd617640ef85d5072607341af83bf055e081c00480b510ce27ca103c6350dea1aec2ec81df0baa00940e687eb077e0abc1af8f15067e12ec1c9820704ae06bc040956f0f8118d63f585d903be175401281cd077e0abc1af83930f8636b2012c5d90fd612ec0ad85b70f6216fc0ef85d50726067c11a80c70392070c3a089af135a235441489570dea277435d86ab000e001405a845101ce27cc2c68229022e00fc268816f051a09d420181ed28f2042432882f727ce1e9c2a99279254248ec31a802492af070c1c98957000e001405a80e713e608a495490068e83070c0e487eb0b6e1ec42ea8393033e1d0437a86ab13ba001c00280b508a2039c4f9858d0452045c26889da93bb1bd435d86ab0b321fac2db87b10baa067c4e680eb22ba274c03280630a7e14ec26887a30cf607b23a0c1c303921fac1c9819f0e82255c0038005016a039c4f98229022e276e0b7828d04ea51e49f3832d07a22244ab79452939b175406f89cd0651255e4ab87890f360f0419449d988a205bc2c684d128f1275e05a89d5806627ca4e9c147003e02bc4f949c792d21bd24c8d1fd028d255e1c9879b0f121f0c29d83c100ca039c9dc80af267227ca49bc95713221e044e38eb888db11b449b49cf802e2736269949093930154134499d9d6e17644ce4975815e25d24e3c8971d7d26a62c889a8938b16544e1c5931df921367818e6d109a3c4a4e0c889119e41a43258e5c937b192c51f8eda9377261471b49a3851a4b5a4c2c3f10881255ea1c8e1d1bea38544d18e1089d35544a1c898506f2255c2a78e391dda13a478149859e263aa472383d306660a4ca8f4957aaa20de44ab8e311c1e16f4199801a92af0de41498c2326e622442de88ab130a3b8a472ce9d1e0623947894937a872255c6fd8e71126e397a4abc3a30b7e153c51f8b6f297a234446d865b259e204c4db8dff12ae37da4dbc29318464aec728495786f21ef43df8f4d0e6a1cc434c8a730ed91846149878118464aec74d446d86e60e8c2df9439136e18445838e8f1c463bac1978ae908da3cac39b873312ad26e6a1c89b70c22388c3c08eda936f0dcc1d185bf066a153c00d461187462ca430888da936708a415182568d273aac3498e10935f16fc32585df0a9e3ab24d6c4a9095e3aaa4d4c5931dd926967358dff07ca3992274c293095e13a249bc379052624da4d1c89726062ca24d0c3d31cd9267625f899c933f12ac9b646e58dca030a4cec54d213921b62de84a110d9266e5f083ab181a036420b4999985e30245fd88e58662239220bcbe1182a302c20b8c0c932b019400f49919caa37d44068e56931b0c2c48482f90505262e0088005028d045e0cf822910ce045c0b7498988ce12ea4c3c19f08aa3dec115816e923b247478e4587842a161a4c1cdc521ed2606109891891d31ffc474497f82360a024bec54f26e525de6b987eb11e925d605a801e92df0a5c11183d4801b08bc15c800c92db05f41e849698d761aac0f6495fa5f20b1a4aec62f11cd256636a86cf11cd1bb614f93050dd9255e36b86d111cf239ca06494d900e22ca49cc5950bc24c0ca6d4841922a210444b49259056) (ReplayFast.packedGroup 6 0x22c2ea85370a720c3c17443b785b211b2187c0650ef64cca174c5d5072606dc2b98539039a0d740d8c7890f220bba073c0250bb2077c00e808b011e24fc0d8880301ce072425885d9096e04e43d182e90596019402c875881cf17640ef85d5011607341af8f15004a06c44018541003a24fc09c84d1011e0e4c3fd87a30f361e9c1db80e70962020412e828d0eb212c42f188d51142101c18784e91d8e261475b430f8bb2211c25885e311b6204c46a88a113ce18444dd8e28836317640ef85d501160074012808f1ed206c40e4830f00ca0d8e29d85370ef616140cf879105d20d947e486e085d30e4c0cf82e8861f17640ef801d127e04e40d881c9011600940478393033e0b2c174c1fd13810b8e7e686c083fb000483d41b1803a04e404585d903be17540e6835f072624fc268815b03fa11c4012840507360d8c78a81b1011e067c3fd89c105d20b8c10c830f0b1a0edc040806d01e214ac7f143b783c61c4412e430fa8721764a79875f076e12dc23686f91d6e154c187446d8b7e11dc31a41fd812253cc227859882b70d7c0ff8f99055e095a047cf69127e17542db815b13e61d3ca9687eb02721aec355896909a216640fe87a70f4654acab780e701d6023c20680630cf5023e4f985b70f62067c22a9413011e148c3ac40e7839a548c31c80e683fb16dca9686ab0d7616647b4896913e604e43a787b1127e17540cf846d29e61034335845505961eac5238090811717640ef84f50386007449f8393011607f404585d903be011427a81c502ce007449f8393033e04e4165837105b62702045c08b0a5217640ef84f5038a059c012801d0b6e056c4f9952d0fd6261ca0987a30e2a55bc3ac481d81420f423acd3ef083a487c93842d987461cb2045c5d9072600740ef84f5127e059c0e281c301160b640fec1b70aea092c0fe87248e5b0eb4aab47258ff63e6c1b294af06ad092e0b3824b0596024216cc93f02ce13d404581690726067c09c8455059602442c482d906e20b6c0ee825f0e4a0edc3fd4725a7364cfc3d544f5815e1cb2045c5b72a5a1aac35d85991ed225a43a787b1033e27cc09c84550596024416c939b0cd61eaa012d30f003b17640ef8025103a022c05d8f3d09ea007439289f513223c543ac95511122213445585bd120628fc78d44f5903a022c79e80bb0bb2077c0b084f5119727944dc481d93ba022a38ac715097d1d66aa89069136e38023a0c57309a626c2073c08101e1022e07384b10bb212dc012808b0aae077c39285d50ff61e9c3a08759035e02d43e09411002201642688f1509d11d662ab87410f1e1e9c25885d9096e0e4c3ac84e91e2a4f9c589899100c60d943e084871f351d662ea83bf054607344ab87c28df3175400f84d109d23c54032941689a30efc40e444589a214e2181c333066a394a073c5d903be009404580e70e4a067c3fd86f90e821d640da80af016a0c0c3bf8f15282e0f044ca43038baa13a41df82a3039a0d6c0638329139a134c1e09513119614dc3af878d0e3e4bec2228407093e082c181854f0bc6233c457888311ca39b2181ce7306063a7a3acc3930e0213a478a9515132242823a0c16902ce07140e184e904520a8c84546f98baa1c4c38883b70df20f043a085390a7615cc26882fb081a25d41c981b7028e00fc01989b3132203c23a0c169038a070c98a84e88e4b396c7638ed90c3304bc13b40e78116176407381de822f12a478840e78b62132c2ea83930ff6045c30c9389110e1e2428084fd035e1c0407381cd06be37547cd4619904216c4265839302c2059c12582cb015e3e6c2a6cdd528ba13f208bc8210baa0e4c1db93cd0782059c12582cb015e52e47cd408b8bb2077c04585b70f6217540cf847b0d56273c04585410fd655bc2f188d1114e11ec34b83930b6e18640128117028e06dc0498efb0eb2359a08bc08b0fd6176425d83930b6e1e9c30c81df0a9a175400380b513ae06dc01f872503922644114811713d209d49f34725839a03c41df82ae8c33155c045454d8b6e1ec41c9819f02d205840b381c50a42155c4e9800708a218641638fcc811717640ef854d072616dc0db80af016a092c2ea85c30fd627bc4e9846d00ca022c9c081cc88db14ec95b87890ef6271a045c0af016a092c2db87b10baa067c2068065039a0d741af846d0f12022c916446da9e611b44b486f50d2a1d2c3fe454d8e4a06bc01285d903be17541c987eb1312262c0ad89ef13a626bc003803f077e08a408b89e9039a0a3413a93e7065a55bc4ce87eb2ade26a41e88741112216f44558f030a9a178a4f7c5b70f6217540cf801709a60f042c6878908a21aac37a49af8bb2077c2ea8725072626244c881cd06be1fac1578866933b26747634989a71226bc9b54725835e17640ef85d502d205840b381c50e4a274c003803f13d208a44c449e98b6e1ec41c9819f02de097c16386ab09a252424c4c5d903be05840b3872513a6275c0e187eb09760abc07848ad84721632392c5d903be070c0e2816702c205a42db87b1004a17541c9819f099620842c682cb088a05bc84a82c70e4a14d430986f509fa1fac34b898907de4ff49af80f10f560a341968efb095e164c22e88ad114e204c46883d107a63b024efc58309a64d347f3847f0d6e12f2012c9e9004a3cf44ef85d903de077c4f7899113eb)) (q (ReplayFast.packedGroup 6 0x163422b93f5026a3d84630816c87371704a24437b8ba606dc2b99355060e14fa1b1c3070a750d760408758860f31849b4829684ab200c12a94130eb1095665b8758843713d40d78975196e1f02031c16b02c6007a012c5c119b9007600e802500c607063f58c36804b007401280630382086c49787eb04aa164c60d421b8aa6086a12ac5bf0bb2306c12a8891115628442f042db858e184c10f421b8436070400e802529ae199446d881300c61fac12ac3a320d22fda10dc1c1003a0094a6b80630fd617640ef893f061e199446d8813074652f43668c1b038a086c146941d07a1086e11483bf20c228320e2cc2507ca2fa20e0c01d00c61fac6084063804a007412a8063182a30e460f8bfb06f212ac09784cb0aae154c19a85e311b6204ca9c8deb175e545460440638bb2077c12a8045004a00741c9819f0baa018c26585b11042155ca8a858d05b6115c3af8135271214d40b381c505964ccc1b88613058d018e10d83a30b7e095400e802500c630b460e899f11b6204c12640638436095400e802529320e4c1bc806303821dfc78a951502d2505c1e085530ae601944f382cf12ea0a3434b874104b600fc0db41c1803a0094a4c82550436154c33281c1060d018e1bc83a30b7e0e4c2a0866516de279c167801b11b61d7c1468697065a204c7a683071e2a05a4589832700c60d94161897504b90c1e601880b17dd086e2ec81df003a09542df80252932302c25585e111a24b3c10d84cb0aae16c46098bf106fe1ef439785010f7e1a5c60883932a2a06bc38082ea84ab00745e4942f004a4c3c1bd801d0bb20c3c183835d096e09521aec307003a0094987830f06f6176425b835c84ab52642a98255185a30741f884ab24f10d76a4c854104aa30b460e8c0707e212ac19987a724bd0956332825511b50c1e2df8025261e00742ec8c0f1816267c4678929060d0c3e19c88bc860f30347ff87fb057e2f82175cc0b181a1cb45f084a10c9d0b6ea4c82db0746549449a8813049a3d348348bee85b716fc6058bfd181a0ea423b917e84ef153c617425590260e8c1bc941d079909368348bf88437303c609889717e107be2de8c2883c713d40ef412f985e2fec0978c39185e09dc5fd415b86ca24c2012c5d9004a07fc0f740258bb200940ef40ad8d7a1ab40f640598d7e007a012c0251e7a02ec2ec85d500b202b44108135137213444f581cc815b02ec01280591e7a176410d81151195016602c80250baa3cf405d85b50726067c4d58fa9026626e426881cd06be24ac22a840d1ed2056ca0a81ed0d5a3f9c4de40599e7a02ec05681e31e7a01640128f15017616d400e808b0aa6093412a811513724d3401f82da815b176401280591e2a3cf405d85b5003a15042ab808b049a095408a89b9015a278a16dc5d913c109562ea85d9039a0e6c246875f13be14fa126c9991871086e2ea89ec80b3009478a85d51e7a02ec1c985d913563ea409989b909a207341af892b00b211520f1c821026a26e4443408b8b2a164461640258bb200940f785d903be022c03285d91e7a01b401287fb00aa4ccc4c8877b204d0726a5c8920811717640ef85d91e7a01b401280bb07261754045803f039226943a0878f0a7d07262ea88870e8214da045c5d91e7a01b401280bb0b6a0e4c4d28991134a1754114825f13be1af435685990a7d01b60e181de804b07fc00e85d903be070c79e81331f5217542688bc917662ee45de80990db61294a8d401d8bb2077c2ea80250176007449f8fa9137213444d58f3d0b6a0e4c7b4808b039a0d7c0ad892b08aa01b420694150ffa1ab4225848480db009479e801d0176022c2ec81df0baa24fc7d489b9039a0d7c49584550726134478a89ab00b307fc02c8081220601b410d853f1fce1adc3fd405984ae016412f408b803a00940ff85d903be24fc2ea81c903c6022a0ffc74f25d5078e7d48f3d017616d41c9819f00ca1154165844d03fa097c35b8045097a0862045c5d903be007449f80251f5207242ea80bb1372022c4d58f3d01760e4c0cf81ff05b609247e685991fd614fa045c5d903be007449f80251f5207247b485d5017626e479e8363008a17640ef801d127e00947d481c91ed2175405d89b909a20e4c0f1878b0f2e0bb43bf808a83c701142ec81df0baa009405d801d127e3ea44dc8f3d0b6a067c29f8583043212f40f18872843311fc183848281173cf405d83651ef6241402cc6b7055d00d676080d71c3d00962ec81df003a24fc01a80af016a007c2ea808b035e00941c98219253212dc258830f00ca01643d187588433009400e808b006a06d40d785d903be24fc05780b5003e0954a1c85d509a20864032853b282e1d7c1db846c843300941c9801d011600d40da81af0bb2077c49f80af016a007c12a85d5039a0d7417581ff049a17640ef85d509a23c5410c81cd07360d7ca1c8f69003e12c4040806d081a1ff423883b7113e1d7c36694f30d2911c62ec81df0baa1344236c6f9108d0bae179879d05d509567b4874f2a5a1aec355896904aa166420690b705e10ba64da85e281cf16f4789408f895212bc76f4035811600942ec81df003a0e4c04780e705d200d4236437b87261b241bd40358962176425b83930e4a1e9c01a87c088db1754187c1cd06ba0bbe3cd87a705dd0ba61c980e7036e15cc2ec81df003a) (q (ReplayFast.packedGroup 6 0x264a0bac1752a4100a6114802884ff174c7b0878504fd13c60b487850a3512fe96784be88bb0ea422e44e38db62fca015c01d0fea00aa25fd4b7124900ae0158bc488bb0eb45ef444f8fde52620eecf3d01760772221d1cf01ee456a1f4c5bd29610b3616695768053084c1f4802906e10d9e150861504260d9a13fc27f064d0fa616282150a290f663d984e281eb35fc62b829f1ab101f68e8924701ea458a02dc553088500de265803700b601f201bc037006613fa02dc05b00be52d2110c2210a6d078e0f18eec87af25d40d7825582c61dca0f1ce670c323bf2059d4750a6900ae015801d0fc617643fa81e30aae1e9c0598039010655743a38081097a12c412a81c30f8109561508f1507b102ce015801d03c6155c3d387f50bb20f5c25e84b107ba0204059915d1e3e095429443db8d56331a1ebc01d0fea1f8c3f7802b08b90c56303943283c700740f183b3054200e4022802b071217641f482a1007208a43fa87e3071218543a383d7062a0f620f1c01d0fea176425e81e284ab070c0ec41e387b612fc0f1801d0fea12c4040802b003a1f8c2ec81d9038603ac8ae8f1f09e2095429443db87b600720f1c01d0fea00ac2ec8081097e078c22744bf810200743fa85d9097e55bc2a9894688bb315c6ac8d810dda35fa1f4c2290e8e07642ea81c3040e0fa21ebc1d907ae4a220d1c1a32675113e25e80b381e202e405981d907ae12721f4c537282e1b82015c01d0fde00743fa802a87b30ecc1c4936f0c2a0f6497c92f70ede0992116c22d003e113c04843d9876608a4845936f0022257a047d1f1230605dc908402b803a1f8c2ec802b00723da419e81e301d6023c0e780bb1e7a3ea427880e902663dec02c8fc90b3207b425e80f1081a016c02e853b0f4619ea047c08f00564c3ca1c801d00721f8c0e786ad198e1b0435d814b0c01078e1ee801c83bb095c1ec80e384ba191c12b402b803a0e2401580bb1e7a0f7407182290c3e095c01f94b881c7007401583db07ba0f5c79e81cf0bb203a40ee80e30aae208409a84f500b24f9c035941681c71dfc0748f3d03c600cc25e80e283c7051c27a901683bb00ac00e87e301d613c40e780e907ba0f5c79e80bb033e0e242ec81dd0aae208409a824b00b211c42be91ff0d7a1a9425e80f083bb11746b6402b803a18e41d982a1045215d40cf87e307120f6c0f185570b6220840ee890902d600ac9b7861506ce4bdc3db826482d7084c0b593e683bb023c0ee86cd07d2170436483af29c6227c49985950b2621249bf8e948d9317040478711119e27142f043e999f24fec36441dd87660a84114819f0712201412b825d036e215c12481dd29be1eaa0f1c5d90976023c00e81e307660a84114838907d24d5c433802b21ce05ac3e0402b845203949d680070056095a0f1d439011e00743f186f90d9a078c2e085e1119e1c46965937f1a7d078ea1c86c903c51be61d982a104520e249b7880511ae4d5c3e188671f1d0fa6114819f07120ecc48482a126de18541f48213035e25d4a0881630f811b862c2872b06e11b264a08d3e8c7318e42ab801d0aea1f8c1ed808f0d5a331c35f86bb0efe1b040a593e727ae14ea048c01f12ea0242360c5c10bc2233c965949f10fa035471846bf8b2a164c71446bb8b82178446792cb26fe383c4df8e068d5b023c35588150b2a164c77c46ab99d61e0467c4639803a1f8c2ba86391c6a50e4355854f0d5a26fc71786191bf11ab67158e311c8e21b470046ab9992186465f46a58022016c02f853b0b321ca47e646398aea18e42578ef919c63ba44208e628c7350e42ba801d0fc62054a1c863919c6078c59488d1199a2d0467b40e3816a038c0784695a6161e8c3c6866d263e14ea31cc6a50bc2233c965891519e115d60e7801c88bb34bc30c8d7e818b111c2c980c50aea1172219c43f086645b2308c3a1052633a448a457581261a5c3804573982a266c175830f174d14ae7ab8a3e8a53050c3e045018e9e3e7c470938289eb05ac0b1805889d30e741cf8bde88ef307c2508c2888e3132c29a8069279911b61498d1c87ef0e8c1ce8cd6876f4b04611437b8b7a111c250849686c70a4c854435d8996155ca8a42c7894a2fca07fc5d301fd09562ab89da8497155c3bd83f6843708a43fc416182c230ba0f1ccf5199e186467d4161973e2fec81b8c38803b0074a36415b8a9e33c202cc0590166007a09cd103298e097a036c7b30452219200ec01d076e01b43ef801c80db17640ef806d003a174c2ec877702721e8c3d3868b097a0c1c29f84d30436174c183853f0b0615cc2ec84bd0d161ecc1c9819f06f6086412a41398eee0d8a054c25d04b600fc165406d803a1f7c2ec81df003a1ecc1c9819f0bb20f0c0b084f502ce01b429487a30d1612f40f19227015204e4165837102b6531c3ac40a9a44e14a40b080a90eb1078e00e806d0f4e1e6c3d1852902d213d40b087770bb2078c2ba88d7049641dc79e868b0bb212f463083c30f660e4c0cf82c707fa0d72163c607058d01b600e877708da0074630816709ea05842ec85530d1612f491393f523064a34036939b0496010420f927888db00743bb8c6102ce174c2ec81e30ae64fd429a42c78c161824163938688af018498e43b78b72155c3bb8393076d078e1c981e3036d0ede2e984cb0a6a01a40cf87b30b62) (ReplayFast.packedGroup 6 0xfcc4a642eb91b6204c7a68ca6855b0e7c23b420f855a302a00ec01d285d07165e58be3082e2fb208fc93929b61a842b5948e81d337046418a551d6d0236a328eb51db232046df85bf15a100c6a328031011a16fc2f088d1105603a462f893918f503a6828811f1d5900c675a8ed919023b146df85bf0061023664190511d8d00c62c982ea803b023401880e9038a00747158e290d7e0e8c2df85e111b6204c8348f4d1bee0c3c702401d9aaa16f400e820f0bc216546e684dd1df9083e46788db1252204c7ff80eb1b9d0716074808d0062071471486bf1c4216f42f088db10263d3470284f11c4618641878df6838b03a40468031003a07143ef8ede838b16f4107859506f20712107c5bd073e17546e68375051e03ac9ba88890eee004c2b19439115e1b342658557299e12520e2c39f26ea0a3c3ef8dca81d30234018801d01d207141078d8d1c6238bc20bc5bf1271083e2c985bd22fe236c409820f06f224e47a68d971b0e0e8ca949069079a0eec0b4875f22023612107ce47082e0e8c834830f1bfd07162c981c5025e13242f085bf0a6e30a2097cf13025e3762074c01d0062023410780e91b1a38bc6d58be481d3164c2de917f119e236c457881301d2105c49c842a882f365470683752075083e00e8031011a105c23d84c90bc6153c1078c211b563742264c8d111b64b3c40994db18462f5223dc7df1e1d105e2c985bd082e45fc1bc8375119e236c457881317b203a414992bb1b6111de14786a10ae106d626481b488bb0e3425f442b9e9a361a20bc39f0b2616f48bf9375119e236c14788af102603a41e683330fbe36ba1d2cf4d1a7d02360468031003a0e9420b87eb1c4d105e20b842b0fd63b7a215c4dd0f022f4a20bc7eb1df50e961d28593003a02340188417085618b414a87eb17d110ae3f58d92882f1fac72243a58b2600740468031038a0e942df85e111b6204c07587eb1bad0e963f58f10838b0e7c2c985bd07ca45fc46d881320d203ac5ed8da505260c3c29040eb873e03aa097c375051e5482075c28f27490236046946c806300c4075802b025e3032018c0eb28ca00c41d281c51c210e96018801d0b7a03ac22e82ad982624e45e840318b7a03aca3287df0bc2233c457803101d23aca107c4f1006107160e28eb6823f53ec41190f31b7103a62ea8f611e2a1b3407440eb8fd651b400e808d0bb203ac25d8ebd1c360ab41079257023e2522046c3970baa068401580311ec213c478a8f1f011a4eeca14899113e50bae05386b2841f1b6c76b41c5875a193a0dac69d116505d65328ffe81d3031c1f44031805603a40188529036a13a4ab687eb0fbe1f940ba8476806303a4018802b018e07146058c0d17a22f845fe85bd12720e9460984170fb230420e2c4e9038a1f7c3f5949927c236ec17541c5929210ac3eb8c250b7a306c2c981c526ea0dd45ed40e9896203a20d9ce1b023f0a446de40e98056047c074845d0fd6083c2b981b30522386a22ec57d025e1e0423d420f823e00c4063820f0b263aca107cebd0b7a01e441640e9823e00c407480c700561f5c3ef801328ca1b3409783d3119e22bc1f48eb2825f3afc22e8e12823f00ac6dd85d9005600c4107811f0fd613fc44888ab025e14dc48189c307a504be27f8891115616fc097949b0bc1047e06385d9055a12ec46c92010b3218042c9811f1df518062de83d3105a236c409896c8b333c442cc85931dbd16663168dd6841f03a428487c90fbe1ddc46682ad0976030491b925b0cc6236490082ff00a61dac4898861041d06d60da85288aeb2f647a68bce88f711ec70e4573aa4e387a290d2bb1b6511ee7098d890a42384222eceab29ce36da018c5d9096e00c20d9cdb70f023622018c5d903c2176401881de825f554423d857511224c3c45594390c6900c601887df0fd600ac0d9812f0fca11dc294845d02ea06d6a3384a117ca0a3c5ea41758ae24b5c2b98889094224a47ff8be2825f00c43f581b30fbe00ac6dd802b036a05d40974573982e1a845ea45299816128460641758996162c0ba8c2917b6307c61c85218b7a24e2097d499005604bc2b984e927c20bae9ba952103dd06d62ab8541293200ac2f188db102604bc2b984e927c20f3a097c12f02eb52640ba82ea836712c429485d501020114015850901e206d40d981af0b3236ec29091e68b33067c26589368a434564078818524a21e9c3d1878f0f36148498588c68aeb55442ba457d9db2387c6e094e71d6d15d623d8889112224a445585750b2a164c35f8efd1ffe3b822bac17507a614de7898ddb1b563b8a294c02b0551148694c875889ff554423dd3a5079e0de46ec8df10f023652215c5d909760ab4ab684fe80631764a3681df010200c2060c89b052a364a018c0c10fae00c42ec84bb00560ab421580f108f606bc2e1447b8bb212ec15680f10b6e0e5cab786f11b764932215d56f0bb212ec01582ad129214dc8ac924f0d2a10ac92940c1834217643fd8297002602042ec802b055a55bc25d84ff008a03c40da921b0a4215d2018d56f0bb200ac156930b0a521fec29b80c100624ffa060d56f0bb212ec01580f101824ccc639847b0aeb154c893453781d6176425d82ad1292473491b925704d62fa2294c2970026146e0b393f4806300c44ea45158f2242da27fc6c7129203b492a44f58f22)))) (q (q (ReplayFast.packedGroup 6 0x743ec87e701fe0b746138c01037a10aa001c031003a000c3eb87e300ea021c05381b5018e047c07480a5052a028440841b5810e0dd42c98f1501d20a546d58d3f0aee3c3a074cc250b7a03a2053c0c30d9a1f5c01580a7018e375c2de86ab0365047e3bb816904fe0c1c28a40a780563c546eb85bd0366236c40980a6810f00ac6de8087014a047c76a4087981a16f410740758fbe00c625580310006164c03a8087036a1be41ba8c37052a3a9c1ce93750b7a3c420dac5931e2a031c37c8c37052a02940838f1110521f42043c0750062164c2df85e111b6204c04381b506ea212c5568333180906d603a802b1a19029e69f8f4d1bd9021e03a80310006164c0b480a706ea212c04340a78b2616fc2f088db10262304015830f1b4101d63f580a7006200ac001801d036a07ec14f837500e90a7e0fd801d000600ac01880a7036a37c41bc807580ea14da0fdc0a70062164c42580a700620074001802b036a192c46d8813005607ec1bc8d0e83f700ac55683331a0106d62c982631e2a031c0da85370b7a0f4c46788d111aa22bc967882909320dec32e81fb052a2eea0fdcdf114d24b64816869d0d3207ec47c88b90e660c3c6d241b58b26192c46d8813109623041878cfe814f000c01887eb0056029c0da8bdb187230240dec6a1244106d69f085930b7e178446888db259e204c2ba8aad29b60ccc60340a780564f842c981690d92021e2df95290bc21d7c46d881311822ab419688fd176900c6018956f0062021c00181cf1a9d021e043808d8bb21fbc0f040878062021c2ec87fb039e000a043c0310056021c04680a5023e326ca7f85bf1e5102360158031010e029c0468c5f0dda3702053c711005637b43768c62810f03b404380e90b7e029c08f8c3881d324e461a408797222f645ed85bf0ad100c601887f5085500c600180310fd6073c0da8087039e16fc07441b58056073c68140879db23054052811e80631fac01580870fea00c20a9c29f089d04465c8882f1799021e001807f039e04443f58086822316f42df8ec0810f073c78a80c702d200ac2c985e1119e22bc187808701d324e46a840879b6e36fc6cc84471106186420389a51b7101fe2ec943a80eb16f40d987510c82236a018c5930a1200c404684d701d21afc2df8447036624e446788d11486369c62f8929115e20ac967950b12820ea4a7d87cd0cc242ec3df87230d9e04440da4003a08a1dcc001874700061dcc67c802b0b2616fc2f088db10262eac03a8cdb00fe32f203ac02b0b2616fc2f088d1259e1fbc35640038ee655bc3b98075003a00ac61b85930b82000c2f040758ee601d42c985c10bc2233c96590051ac501d62ec81df0ee600ac2e085930bc2234496787ef0db9000e13184af0b82235441488d1114e233c45792cb0b263c445c18def088e31a406a849906f602941a581bd020a1974230808702a6053403a81fb11f6000a3b9c5d926911dae8888c128ea33aa449c8db28e8f128467547418fd632f2396c9391b791cae00080288e2b3afc30c8eb88d8f0ce4a2d46bf9b6e31f43f58a551d7d069619c81a487d30ddc35f83e92a7220d40c0875085d70bac66a46bfa57e0ddc1f481872a71113e41788231b450d6611489b306b2038c000898c838b16fc53287ca803b007422781c50fde1afa0e2c1c5089e007436387e31c551b1e0e2844f0e2a2f8c363801c8e2b0714015844f1b162f8c63395011c411b1e0e78cc1137e3882227c6c70b2a071400e87150b2a113c3c087ef1dc11ca63f58efc8e4b073c67246f1947e4c1451346c7838a0074363956f0de21f8c77d46f1875a1bc444f47158fc61fbc77e46f18db63b7a0e2c1c50d8e55ba370c1cf17550b7625784a100562f520e2c2dd0d8e1b8437881c5014a390c08fc593023d0716370802b05ba00743f181c48de31b84363802b1b251b8636382dd003a1b8437887e30e22539c79447118fc61be60158dee8de31b843f18c368dc300ac2c985bf0bc2234496786dd102a1ab437094e729fe073c64d46e19bda1bb40e78c628dbb30d4a6d8bd6838b07145f546c998722f6c0f789388d8f1fd400e46bd8bc6234441586bc8d832f3c44a8c068d7b208c44a8b9c8d7716f42df8cec8d671b6c67546ad99ee536c65e46ab919e22bc17346a59032310a34ac6731f29193e67f94db1a61088611085348c8f153c78c42dd8fde0072053c2dd173e029c5ed46399b221aaa316c37506f2373230ac179223107761c981dc80b712c402d4091859602421f2c59307c915c61c887ba83d7191c0f543e98b2e1b720d9c59322fd014e0298570818303040d942e789420fa20fec2e703f9150e2a189968bff1ee42ff460186ca1fa22a2c54512950fde1d083f68b8f00ac4bb44db8772136a2ccc38510f509161ba82448afb0ddc56045718cc6230a2b5c3bf141906961c681a48a53171c88342ad873e0e8c5f6401d855a14a400e84b1182d14a6252801c89ff165427f45218a9e164426444ff86f2006a278c37906ee3222274c54f188911de1cf83a31c550ab6274801d094212bc23b802b17ca309c1568bd489d3007425084af0fd63092264c33506e6006a010c021101111ee1c28e0911a111de00e842b935a14a220bc5930b223ba21fac38d10562d3c87b92bf065a0ccc09084bf19aa53343aa8cf2841f00ac10743f387ea) (ReplayFast.packedGroup 6 0x204c46088d11056400c2c984af000625dca9487690a9214a41b18c491a4634c46528d13059e1a5c014406f8076000c03780c30fd62fda061c3a30b7e164c19a83731182006c4488549115606cc3f58f0680df00ec2c980031782152433288db1026230446892cf16de1d943b083a3049a25541bc89e7059e536c34c869d0ffe21bc14c83e517e500ee0378d53000601bc4bb803b018603140f18c110c96233c49486fb034a3a243a786f507221ec4a17820194320ce434793291eed078e061806f008d0316061803b000601bc76780c528da36f400189771822192c05288d1116e229c2c98e59072e3af45f386970dea4dac39792491d85031660884af0e5a3b52061c00300de25dc061803b1d9e1fac25785491a0622546a840c38076000c03789771d9e164c2a485df11a24b3c3f5876a807701bc0018ecf034a353c2c9800312ee029c2a4803b0c96233c49486fb018a078c66882bf0185031600189770076192c46789290df6234496788a7095e1fac1c9819f0a92164ca1781e31d1639242a2837f1d0a0b3c3de85b10d2e1cbc061822905460efc3808e8306b603141b883ef1dee4ed2061ce0301863a0a0f1d42f0726067c1dd81e304520a8c0fdc02912121ac417d82f920b9078e68b800312ee15240618d468353068c0a3403b8fd6164c0538549174e304c01d8bf1057e2f840618c0c8077164c0538ba70a92185c1bf8bfd085630340618be10052176c34b874880530a8c11483bb0726067c380825906b602bc01483710502038401d41a580de51b2043c74f0f3d01be037808682a7360c44a8d10810f1fd46c0406f810e1fbc0374111919e234449492cf0df62f3ca6d8c0681eb1da428e406f839e01bc00189770b2616fc2a485df11a24b3c05387f50d5901be0e780f5000625dc2c985bf0a92177c46789290df61fd40888d3f0072164c0018977014e0cec67b84af0b2616fc00189770a92177c46a882911a24b3c053822907660e2c0cf80030bb233341bf87bf0d2e187c50e8093035e0d9c1b880c705860414a13806f03490446001897701ea1fd42c980a7198e16fc00189770a92177c46792cb0c7103d600189770b26029c3fa86e0810f1fbc04381750a9216fc2c985df11a24b3c07a84af02222e44a6d8b9c822320ac799882317b103d60ba85930b7e15242ef88cf12521bec04380f502221fd464d893918c504462c985bf0a92177c46789290df6234441580a302a6433c37694ff035204846d885fb1bc103d62c985df11a220ac36086bd02222e448008bd8810f1fbc3fa817501ea12bc61a8087173503d60ba85bf0a92164c2ed88cf12521bec3fa80f51a7d069625d87c081eb05d43fa81a50b2616fc2a485db11a220ac07a41a5871216fc2a485930bb623445cd916f067630d43548bf682eb000c4bb411f86721d3c7e488e105c20f54a3440c38b2612840ba40a7875e466a043c47b12a100961d5919a803b0acc1b781a48007000c00e829f0056021c2e987d70dca030c3bb862d0d9a55bc0128d3f06660e746f588911156178c05385410ac650e408f84cb299d047e31683cd1112224445788ab014e157c2ca84951dc1029e2f085bd1dbd009600e808700560a7c0fd8003004a047c78a408780560a7c0fd800303c6029c043820104fe0b541ba82371df50b560158dca846f16fc0158417046d09fe3f5808684030e5c2db87b1033e132c98785570fd61d342e1936b05ba13f4a8c86c50d1a13e42ea8461040108de1e7827e810f000c015829f0c5a078c0439439046d09fe1839372846f029c11b8c1f1b9e3b8c77682950b7a25f211bc23706662ffc6d48e8d0952212a11bc5bf0931021e001829f03c6021c053c3a3073a3a5a043c003053e078c0fd930f014e00ac31683cd112222ac0438efd183e240c7714087853e000c0fd930f014e00ac31683cd112222ac447882911164b3c43c88891252021c3d795250ebe09fc3978adb1d2a30746e68e651dc20ad4371829509520f4c16a85e30ace06141a8823702150c1e00d8333060d078e015829f03f6021c001801d0bb2058c1f481e303be3c5406f80e10956113c1d18efa889f113c77d44ab8406170a1f4c7eb03c70fa4001829f005600740fd816305ba50e40f185bf07460d2c24cc3cd003622442a788ab0c6a30621f4c0870bb2132c2ab951503bd009601286e50fae058c24c83e90742339466f84e519950fa6a1c862d1cc60cd41f440258b7a009224cc7770186174c26585570a6a11c49fa44619a7e23c4671444f8b7e0b747318335082e0fa600d83cf8a9e3ba21a5c3351a4d08061008ce71d2e170414e40a7866a029a100c3a30742339a0b1c77f0772067c1c7833909b60af47b486c702d61dbc0f68163076a4cf4100801f05da08bc0fe430797fe0a546d442dd86ea0dcc6cd429f810e000c6a2427f899616c49878557257213f409d8692841f0a546e541fb810e51b20dec3770b2e17041d083e90bbe006c30a9482836b20bc72a40ff98f63adc6da8ead0b7e1bc2074c3a311a2236c4158813257e2d3c1e78333030e3a546d489cb059d029e1998e4a810f021c3fa8003039e00ac6e58c1b190e540476f4087810e1f8c3fa80031df5021e3fa801d0006098c0158ce31b962c5460d85bf2ade0e0c3f78ef880eb306ca768dca806312a477040038062000cab784af0942)) (q (ReplayFast.packedGroup 6 0xf22054c2a307760e4c0d0822903f500ee1c681a107760ce415e94cd11c20bb47e68fc903fa0b8411b4029800600a401d87df12ee1f5c6bf85930416234496794db1a1900ee2c9800300762244455820b12ed00ee0018029007602a406287df0fae175c1e18393033e164c4bb85bb0a92177c46788d1115e4b3c0d2822900da0874071822b051a40240b280c71e1e3774173422ba5763502071c393033e01b411487d70bae0f0c3bc82b312120b0c63081e30732038c14683d1066a34c210ec393033e164c1d292d905660b0c34b81e325da0a341e883351a5d078e05a80af07aa13420d2c7d7034a390c1d2821d1bfa0cd40f183d0834b1f5c1cf9069034a39ec10e881d052630d210ec7790a8e2cb434a8c60834b06949a5420b8b76269a060c0c11291078e68e81a585262f120b2c3c312fe0a5a037c39f20d100ee0148593000601bc2578165007625dc2dd85490bba234496787d70fbe36f4a6d8ed482cb00a43eb803b1aa2000c014806f018a164c2e38549095e16ec2ee803b0bb2233c45787df09761eb40d285490b76164c6309273253e0f8c862928d1d7a111c249944123aa05940e19210834b1b3475e8447081212520b2c14b0a260a5c063837a82a70af409e857118b9047e090813b026a063c0a584d0818b00eca1740a9807651b2037c02900761f7c608403b8fc600a6001803b00de047c2578977098a16ec46d8813005202a40a98333018a1d420a9c3d1052a36cc6f78f4d0fd637c2097c303025e0f446f582951b6502a6014803b023e000c1e28977095e15242dd81a500de17640b281df0152054a0b2c03b00de059419a8d3282cb00ec037811f000625dc25784c511b6204c01483d102230a5468840a98b6e1ec41c780a8805300ec08f800312ee069403780290222059497482bf1b01059625784c511b6204c69992fd1a8504464bb84af098a236c409859302220ccc7078c23018a3aa2088d5510a9216ec1e8801b05260de40f18e44805300ec08f800312ee12bc26288d1259e164c29481a500de05942c98cb51b0200a4088869725b2360a0b2c03b023e000c4bb84af098a236c409806f0bb205949928d21184607ae0488d8282cb00ec001811f12ee12bc26288db102601bc0b283351c02308c73f87eb1cf9059601d806f0006047c4bb84af098a236c40981a507a20a4c7008e4502ca078e3f58e4682cb131446d881320d20d3c1a6834906e60f44146839311a24b3c4538879119e16ec2c984e515b61efc71c872f0d2e38c422388770982059409081af1d760b4a0b2c5b1036e218c282415f8a92006a097c37506e6369208fc06f1791044635a802881870e34114829b0c41024615e83bb034205bc115838d1f9a047a037c03b0b26000c03780c3095e25dca94884b0ed206940488d01000600ec03780c3034a02444bb8593095e212c08882bd071e067c2c995290ebe14a419c8ca1077623f49a7815f02ca087467e4111871e192c46d88130b2612bc425852907ca308c09787b10b6e1d04054c7eb040102463258593095e25dca9487690a52024405480c51a7e345415f82ea8153192c46d88130b2612bc4bb95290ed20f946118d3f0fd63a6a048c38f033e25dc2c984af0a520af404885b706721fac3a7952d20d632c417683bb03d502464bb8593095e14a42a4864b11b6204c048819f2a521d7c19c82b3194623f40af816512ea02a468f40918c96236c40988cf10d60f142c984af2a521d7c1d185d906c60a4c1a183d1065a077c15e906b071e0eec47e934f02be059410582cb04da286406385890121030e037803b0b26030c0f1854916de19943b4824d04ba0314088425d8b26152433288d1259e0974a6d8bc50fd62f1a12ec2bd071e067c2c9854916de1d7c0538ba306720eec47e934f02be059412e8bcb043b1dbc1da82ed299a238410e81fc84bb0f945ea424d8b26152433288d110562ec44118b8e84031d3c100952c848f0aec45241e380062f02062c7eb1a7d030e06187eb1789030e01d85930006030c06289770a922dbc3b48c04818b00ec061806f0b26000c4bb955f186a152433288db102623449678b6f0ebe029c1d185bf018a078a11bc84511f902a633288d1259e2dbc3af83a30b7e4b5c14680a8818701bc01d83a30b7e164c0018bc10a922dbc3b480c3180e0de4a0e801a83674b3c1bc87bf00361a5c19695351895030e5e085930a922dbc3b28761014e030c0d981e3175a0afc5f541e3857a152433288db1026234496783a3297a1b345b7875f014e0e342df837925ae2b6c00d828d0e5e0cb4054856f11c20bb41238bb30ad62e820d9c5930cca236c40988d1259e2dbc3af83a30b7e0f9461380c584c60af41c683c506f24d2c56d87bf00360a343978697065a02a4176835b048e2864a2540c38b26199446d881311a20e8c2df80c501862eb45f581a10565030e2c9866511b6204c46883a30b7e0de496b801b051a0cb406140c5978e4b3c1bc934b0f7e006c1468697065a54d45c740a9871a0de456d87bf00361cbc34b832d299a15bc12e80a906be503c033946881874b3c1c682350b260de496b87bf097e0a6434c869d10e2263c45c406f818600ec037864b11b6204c4608d2e81871fac01d806f0c96236c40988c111a24b3c327803b00de192c46d88131182030c1bc8d30818700ec037864b11b6) (q (ReplayFast.packedGroup 6 0x9dc16a8b9f009630bc2d6859885ab0f4ca768c908597154c55942778bb21ee42ca8f4d112222ac1058525073a0ccc98782cb04ee07bc27f42cb8b2a3d3444888ab07a6359a15fc5950aa6199214fc595053e2fbc6f98c23112222ac1e98e4c853f0a7c199839d06f2165445f8deb14fe222444889291156165410585c7057e2f741e98df8857f0e7415f8da51ffe367215fc62f0b2a1a6c15d85bf09ba1f3ca928a3f0dae1c8439e8901153e1ffa15dc9a117f50a7e3ef829e82bf0ccc2dd839d06f216540af429f873a0de42ca8dfd17ee0a4c19983cb112222ac1e98e68853b1b3c36a88b885371a5c7df429989024d441fc897284db09b413fc27f086603fa13fc42d087210ec8b8427ba30a5234213917684db553c8c1425d808210020fdc379066a07ea0bad48b02e9094e30392f71e5906e62d781b8849b175447642498902120c1fd844d003d08be480873a841f0d94160852684030e8c44941fb8b3e530a0f4c3bd2241079e1de934f28d21a543ea41e383ce07a444041bd870a094a071c0e3081d06e61ca87c710d236b20bad26f04bd05668718dac81ff49ec94d84352309038e38780e281eb54c424782de81c719c49eb828480db067c1c9806c806300343eb800d005200c43ef8ef8806300a400680e30bb2000c292803101ea165410588db10263d340ac40f58fbe34fa076c5d90fc60782074c6370b1d038e00687d7000600c400680e301fe03b44bb85490b760e3c3d98a190e7e00a4a1c80f501d21de4596808718c209ec060862d02ea4dca07ac031001a00a40ac40ed801a1f5c01880ff01c60034014800311ea1f7c07a88d111b64b3c409815901da3be40dac59525b103b63ef81b506961a5c1e8828d0372083c07641b98bae067c1c9806d25da0b0c0f141b59cc641a40bac39f1c4d05663ef8eb282a70a54a8f40ff806250ba07ac159041503a63ef800c81c700c4a3640878ef231845968673057a06841de87b30ddd00c63f1800d8052003477d800d006200a400189771d2601d62a485bf07521da407a8561091900c600680e900ea1ec401885b7072e05d404380e301220802071c00d01d200a40ba80e31cc6230444888ab2ade1312071c0291d65021e0148eb3010e054c6718417014d021e0148ce3096a398a018c0310a9203a403a87b1001a00a404381a10776038c1c882bd14320ce404881bd01fe3214280904716dd038e01480e30b2e321a071c20b11a2236c4158813036a2304731408783f6021c09080e30b2e30f40dc8c7a81c7038c053820b223233620fdc1fb0b2e30f463d84b518e107ee07180a719b225c46654031801a00c20dec8690eb61a3c1768249265103a63f78075805200340ac800d0bb21fec03a81cf01d101d60018029001a03a447a820b119e24a437d88d10a9201d477c8e93259e3acc64384f10e86093456d8e631b9606ce397803a80eb000c014800d11ea082c46789290df63a4c014800d000623d477c8029041623444158c8700ea20bc1c48ffd1cc503a6014800d01d205662ca8ef881d300340148031014e338a018c02900063bba006c029006200342ca872880631fac0018029001a16547788549287215842af80e903663ad40188e650e7e3a5407ac6fb02b203d2018c00300523bc42a488c1112222ac2f18031183906ce0068595005203a42b094390e4a000c0148ef10a92055c54083af2596052444487691d2a1cfc73288c10fea3ad2006c7eb01d2067c0148003036606f47798efd04160de446788d111b64b2c96788132a762b6c81d8ce70e5e3a5c1dd81fb071e0ce415e803b299a23841768dcf03fa03ac0068e2a83f700a477e837920763a5c0748e67066a41a41e88477183e02a414a8dce837b06cc0748029000606f40fd89770a92082c5b788d111b61da496788131ab62dbc3af83a30b7e00a41bc89e715b6006c397832d1a6e0e3c1e2819f07760af447e803b299a238417683d503fa08bca338c23052a362a0fdc1bd0052000c0fd80a7195507ee1d185bf1de233841bc829d1d220ce439f8ee50a9e1c2c3658b8d119e0a346f48e24837b0e8c01481750416236c40988c11cca0de41a583cc836700a40d987f51d6d06ce0d980e8831b1524261820b11a222dc27388d31066233c45d950f0ebe51a40a58629083e06320d9c029000625dc05381b3039e35120d9c7f519b103a607487eb293503a6001802903f61fac62784f104ba3574278820b11b6204c81d88d1105620bc87b92cf0a9216ec1d18b6f26e652f43b08765051a09b40de827f1d2a06cc074427fa59e0e8ca5e826d04fe356c1d194bd059e09343de86871492243213fc03b071a1d540d28eea837b06f467283f5049a32e2136ca9b1cca0b3c3de8687121909765868ef31de216fc1d187430a56097474883331e9a29fc79588ef111218bc34389292a4a1d8c3b3890a84bb1d0c73085bf0a563b943aa81bd19c200ec6e38553049b0e8c2df93730cca0b3c468882b139507ee01481fb0b2e526c3f88c7a83f71fac0fd820b11a24b3c41588cf1252508c014825d0fea3adc63d8eb50df64b54740872f00760932123c7af075a543c44287610eca091a12ec1fb0416234441580290fea06d2126cdb512a6302a11bc1fd043b08bc00f41b5836a31ea0fdc02900061fd475741a586721aa2071cc8b014e30f2062c33506e6) (ReplayFast.packedGroup 6 0x331c00a85531c8616542e085df06062344467833d070e0ec415e81a51fe231ba00ac7ef0bb2005418385490a9e14949878e34860f1654ab185c10b2a177c46792cb1c8a0ebc246887d0ebe052c5828e0a802b1fbc19e8e4717d6005446782ca802b4b2c5708e0d07620052181c5952ac6382a15fd31914590a3e01d942e812f2f842548e128077025c01d828f1bf900ee01d828f012e0c1c5f481cf0fde0e1c184802b0b8e0c0c46788d11252311c68f81a5057d0c262a98c6b0b2e0c242ef85bf1c890c26468882b2a0a364a183c7e300750c0e63589511c750a3e3fa803b812e00ec68b4097812e00ec14783030fc63962181c7df051d0bae2048440851f025c175828f17ed0c062ec81eb0b762472163c4b1058d0bae01d80970fea2fc472b87811cb50b9e1f188ff18c10b5e204849b05ae1b342b6894318c1091e35393e8812f025c3f1824683d70c4ca8181ea855b30d45cd852b18550a26063849c848f025c01d87df1a9d089636d8ebc821f3ffc6464097812e00ec08741ab8952035c4da8a2c8247070c9bc410f82461fbc0874123821e048c0d3c7eb1dad048e08787eb18221fac0d5410f821e048c1d681a7044a4c3ca658247181e13a460642478f02351a112c8f5044a304c2ca8549075a52f436d8c0c844b23d43c08ebf00ea1e042a480310b6a3ea41c785950416543c468875f116e08947418eb907760ce447e83d5031a02c41808288831b165439794cd02420632112c73f1d0506ae3c08ebc834f2e543c08c7c8247354c087c1cf021e048c3c087f51735048e3fa8c8c821f073c085c7f51939025e01d80970216043c09186db075a165c2a994bc82471fd460a410f821630dc1d686db0b2e1a2c44f410b8f02042c3fa8d5282171e046c040ab80f212c40854097801a00ec0d587eb044a114c2a983ad0b7e1ebc2cb8197297a543c2ef86d10dae234441592cf021e171c0558965184e2f541c282cf0a560c2485d87bd0d3e025c0918721033b2294451819d08925102055c5bf0b2e177c46892cf1056069ca8180ab070a1ef43908246821f165c1d694bd0dae1b44a878761055a309c0878246855b16fca8182470fea3afa123c5bf0b2e177c46892cf297a1ebc0cb8385059e1ef4844895c844b1fd476041ab9e2206ac112854f0a923bfc2d98391034209344bb4225844a07fc6eb41ab9e2206ac2a982258b7e540c61241ab9e22154c1d68597297a3af47878dd7070e00ac156410f875a1ebc11283810b2e065c2bc94bd2a1e0b3c46788d111b61b443b4869f110220ac8448247021e06aa16fc3fb07f20f8216ac5530bbd0afe72286fb1c1504769bc8137023a141a156c5970db6245c105807511a2069474c4277895238b2121c4a91cd107be2df81ee83d712a464641b389523bfa075c28d294102ae6ec9505191d024664f89031921021e2548f0e807700ec1e281a103660eec04381eb186a2fdc5f487b10fae0ce415e83910e9e0244006878301822f5c34b837501d602ac12141eb8fd61f7c15685d917d62fe461c830f0a4a152413b873f011607aa13bd50903d752f436d8c26810f00ec0d982770062021c3eb81eb1bfa0a3e1478e7c83d716cc19c82bd0e9e07fc52d4087807606cc13b85d91cf6390c187839f052614942dd8549057e326c39f8f170b224dcc1ba8ded0456021c0f542bf8b2e1baa13bc7eb1a3e1f7c6c187811ac906ce01d81b304ee30d45fb8be9006207fc3eb8bd7186e137461242778fd62fac60382770fbe30e213bc0750b8e2f6426e8c26836700ec0d982771cf637f414787d71cf90a3e3c08e6884ef09dc1c883c5034200c42d981ff0fae03041478e0b1c8a4aec2df8075112225dc45585d5147e23b471a428f857e2244455828f12ee131469f84a900ea3c42147c5b303421754476828e857f4aec0758dae851f0a3c78c859107a63c42147c5bf0f0228fc77f42779d4a390c14992bb04df224445582ca84571e0478741b383661fac68f41e7895213120d9c2930fd60b2c46d8813045500ee13b828f03662fa46fe83390076175c3bc81e683670de42ca87b90bb20e7c1378bf7061e14942dd820b0a9223449b992cf113606cc56d426f873e16543dc85d90526308c444889110d622ac10582bf0a4a171c1878f150baa368473e80c703d21b34137428f851e2ecc14782770fbe00c422983790b2a00ec5378e0107460aec105854911a2279c167848d297a4b3c14a87650ec21a1c4ae8ada857716542e38d85109612a46fc403b8062114c2ca87b90bb20c3c292820b0a92234496781b515b61cbc317803b05760e8c69042bb8b760de42ca937324b20a5424694bd146e1d943b0829f8d0e239a147c2770fbe16541cf829f051e2fec16a8bcd0b8e152427194bc851f0e7c3ef83790b2a1ee42ec830f0a4a16ec1058549119e23449b98929259e0a3c56d872f00762f6c7ff8bd4853f1f7c2ca87b90bb2308c44888ab04160afc292830f057509de13b8d3f04ee0a7a16ec14b29ed0a7e5e28f4d112222ac2ca83d31ac509de3ef955104ee34541bc8595053e16ec2a4937305262eda14fc5c7053e30245e782d581d6224445582be853f1654611889111560afc60483d31d3909de3ef829f0b2a3d3444888ab0416171c15f827717b60f4c6ed42778bb21ee42ca8f4d112222ac1058525111620ac1998031073a))))) (q (q (q (ReplayFast.packedGroup 6 0x9403685d90fea0d7c2d68755077e078409e8fa90c02046c17893c710aa026a07ac85509e60bc206ed53101ea123c26c8aa48137040c2824047806201b416480250136073c7d4808d0562011a046c1230651011e2ec82c9004a01b4046809b097a03749878045027a31740e7838f0b5a1d540d080470bae42cc0b291130dce0bcc2c193dd10aa11f206ecfa9261e073c3aa856f27260ca40b287fa813717640f083dd0bb2026c0f040a18eaa0efc0d085d50aae04740228329062608ca04dc06d067a0b2401283870eaa53e404d8387077e068415e82b91ea20bb4470823681370cf41c3806d29f20b2401287e3013625dc2dd854903d60b2401283bf070e0cf403694f9013625dc2a487e30eaa17642f188d102b60d940c680a1065215ac97b820e81431d54002813f01ba028425e87c0831b0b041b294f9077e0634194856b0502087497b82652a66480a0c6c3fb027e46bc413415b867a0e1c046833681370cf41c38755077e155c1478329093a003c10e408d8fde0ac403687d710d20b24012808d18ba04f404d8c73264e0c8c2b8409b827a21a41c88755077e14447d4809b04ce083c17741338b5e0684126406d80da00c203fc425252501b6164802500da1fd43f587df00fe06344bb818f02660a340ad832d0b76176404c83eb0bbe236c40983d11a6a01d46a9415b8592009403f8fa900da1f7408d81330e261c1c38c871d031e06343ef83bf0bb206c40e187ab02b60814a0a82f126ce12020e1c2231f5216d41c787530e8a4b4c46282050bca0d440f641b1831a1572099c07f071e0b24012806d0fba04cc34186810f4a1bfc3cc83231ec904ce03f81c30f4e1e7404082c9004a06344bb85bb031e01b43f587df0bb202641f585df055a0b240128fa90b6a06341c787dd026602c40ec81fd01c2099c24586af000206c438f41fda886110c89341d988e6038ca984133871e06dc80d81330651070e164802500da01fc0c780811f521f7408d818d12ee16ec3f587df077e176404c83eb0bbe0ab40e180f1078e0d94160828705f2407c3a9855d0f55070e382855d050e406c1b283c680ff01fc03641b1877e068406f80e104fa1a220c7c2bd077e06841c788b10ede0ed20a1c2951a19046e1c780df01c2115412340a1890e3dfa036c2c9004a176403680a10fc6151c0f081c31f5225ba050c0a1039e22c43a787fa81430ce415e81a105660efc0f083870fde1dbc1da8f5105da23840a193dd002e215405e94ea80db0b2401283bf0342176405083dd03c20e3c0c68fa9031e08a40ff80bb1e7a367c0fe87fb0266247c2eb806d09a202b408d82bf0dd21dd4334867a831f5084050c2c9004a17640ec87b30fc607840c6818f02ca1884050418f9f520e3c3d983bf01be038422a834f0d4e06c413e8c6081430b2401285d903b21f8c0f0818d052e0afc0b289771f521f5c2a4829702961f8c682818f0f4e1e743d280a110aa54c2050c38f01420bca0c7c14b071e4fa4050c1210a92353c04c820b11a620cc050818e83b30b2401285d90476073c2da8fa90ff61d3ca9681ff0d72099c2ec823b039e1fec2da952d0d7207fc3a78fa903b20b2401283bf05920094107838f0bb214242ae8081040a0bcc0d7854920360ab42a18c2a855b0d2c467426781be0384102848a84770b2401281d90bb2078401c87ef047615242dd850906020ab210ed08b043a0d9447041d992ee17641648025031a07843f785c7047607642df8267055908ee62b83031ac635b4a8090511a1d01460588fa90546014411d86fd06a1087610e908a86bf1cfc0f04357877e0e3c7d493ed0c0253e419484d102360a2a1a5c92906950d460d783c706ae43bc353434f9f52195a0f5c1d903d601d4602416586ca0af40b2434d9f5207821a5cbb70df62f2219bcc5710322f1c4158336868712946134337aa0a206468742df899606842d683d908960b7a189c44d09390c0e5e38bbf20a22e3a173d3d504210afe03482e6851f132c42d41d9986e32746f795011e2106361df893f1f520ca4111849c82b7182c30387868293527417840d98c1a4502012c0d90a920a3c00a803b0fde056c01285950b2206341d881490fc617ec1a1418d804a16543f787e30fea3a9403a8f2882b70a3c01d801501b2056c3fa87e3057a1fbc19e8549070e14240c685fb0e7e0cdc189875f041633dca8786a511a106363f182bd076200c43f7833d070e142415f820b19ee234440c818d187e0af419e8fc907620e1c0cf8f3d1f9a0b8419b418d99e233e410588d1259e32f40c6954c82b70a3c01d80d90fc61fd4669807519f1052609083ab0b76142401281570ac21bcc0a4832d0ebe51a4a9b934e8053114c01440d992ee056c147801500761fd43f785d903b21f8c987834b01b2153c18140d98756511c52580d91849056e147801500761fd43f787e3069a17640ec930f19f2056c3598b7a869b0afc987831284434c2c110434386863c021a5c5950b220aec1a1c1cb1e350c4e2ca859718810c262ca85911e2d0c1e2a78f1686073bfc0e58f18857f16542c88cf2857716542c88f00834b15240d24015802a0aec3f18e011bfa1fc46ff8595007632fc6fc89bf17b90aee01d8015197e37d41d082bf0fd637fc2ca919b0fbe380400a82bb17b90afe00a8dfc834b0afc44c401580760a3c3fa87ef0fc6) (ReplayFast.packedGroup 6 0x1bc2ca800b03563b0201ac163010e00ec073837f0b2a002c2dd85490416076446788d111aa2bf47608035115e4b3c41488a109521ef43df87330e6e01e40d5840909361104082942d0da6056a0f7c00b1e31058e043803b01ce058c0f5c595001607bc5cf81c186d620ac46882d482c7021c0e780e7010e00ec0058c1503de154c0ec40e78016021c01d816301ce073c0e087f1193e0d4c2e381ea8383070407341f180160d4c64e41178016045a0f5cdf12a023c4a073c0e702c6002c043803b0fd63b64037c26f00dd071e2548f1281cf17640f080e70016003404385d9038e079e4bb81cb8ff60e5c09941c782c6021c01d800b01da01bc4488f1102bf22ac0f340ed80163b5a073c0870076002c07687eb01ce057a076c163010e00ec0058f190b223b5c788837301d9070600587ef1e51069e0e7808682cb002c0d38ed882c7002c61c800b0381057e0058ed91e360e7c290415b91e61b643ff40ed8b7a0e7c149824081d3002c5d78ccf01370dac41588d10595005600a800b06a631ba043c7730016021c1ed8bab010f0094043809b01da2a240af85c71b26056c721827701d1056e00a8e2d09c2056a0afc15f1c8616544df8e2c82bf005425a815b8fde386a0a4c0151c3a186470a40ed8136002c722409b810e026c07685950f0202fc78740ed810e1a2c40a409b810e002c73e809b0b2a3ca40f587ef1dad026e1d5800b01363c4205fc5d9017d021e0438be8819f165461340878026072c6124013986e002e3ef80251a5e03b43ef8165208a175c0678373033e1ecc005801300620cd430c8163010e00c42ca87e30bb2082c0af88d111b634fc96788130ef2071c3de87bf07a21cbc34b80c1275e05240ad416383fe0f4444888ab023f240c77f4013801641142eb80cf033e1ecc01883350c3230ac009808792ee132c1198557089a07c2009c0cf02ca002c82283350c3230ac01885950bae0dcc16487e30bb2152410588d111a6236c967883310261ef43df83d10e5e1a5c060811f02b61a2c10484bd0806058c3d382cc8017059482287d70bae033c0cf87b3040200c419a8013001637b414a83d1112222ac04384c480271f5c1848ded060e3c3c14a951f1459002e4bb87770466155c0098471089611349cd8671001505963ef85c7019e05940f9c5950b760dcc01883350a92082c79e80bb09fe234446d8121069221e4967881305a61efc1e881f30d2e0a3412d416582ca171c82287d70bae033c1b9820100620cd42a48f3d1e1e12a426288d311b620cc409811f06c6390a0b2c7df0b8e08140b28d6c840b1f7c3eb8d7e84031f5c61a40cf833e1ecc82285d7019e1ddc0098003040208cc2dc85570a364e6a100c7d70fbe1f8c10041739826186460740cfa08a1f5c3f185d912ee05cc01880cf0fbe304475e8ed50b2a0dfc48188d111aa4b3c45087bf0d2e056c1f782ea819f1f7c82287d70fc625dc2dd8c111d7a3b5470d89030a92233c45788bb019d056e0ad94eb035e29442c184bd294d05ce3f189770fae1f7c0b942019d86186476a41ff98560a546ef40b7812602dc0588289020d07c60d085d30f6608cc16f9571262604843978344819f035c16b407180e2033c17441ab80f2154c0d541eb86e60cd430841e985464bea0ecc335073e13fa00dc3350035071e2eb81e883731ad40dc41c38b5a09220bad29902e905661b28158836f49642b941b18a8209fa0c7c1a1043503a62e683828107219c041402d805a03a20c6c18d236208f48d4418da4660e9c92e417382e63b0a00dc5bf003505ce76a8165968e150a00dc3a30035040e0818ffa814302845ab4163a3e20b44950415b8f120db4630414987f20e6209bc373026d04fe6f195011e0504f637d92c125f904de19782008247323c2548b9c823b1d5c193832511c608541aa823103da1d2c806411b821e31aa081d2cd03e103d623181b681431ebc844409b895203541cd408d8b821aea023d39f0515009604687f5004900e617e8192804b00e4a1780a1008e026c01c802512ee15240ab81030b2a029c8cd820b2ac60d0446788d11a7e22ec967873f0fc61ef478c872f01e9040e61a810306121cfc69f8ae126320b2a081c0a70fc63ca207ac4750a7a3d42012c0470142026c16480250fc64c3c0b183091a7e558c2a78647185626fc77f40a1807232c204dc7ef011b176401c81de80db4e6c23f405184ea084c2e24047a84600e601882c9004a011c01c806d0bb22742023c03100da011c16480250fea17641a6808d0bb20b24012806d008e026c02887f5077e046c02382c9004a01b42ec83bf0eaa1fd404d805106720d3405080f5023a05cc033810310aa0fe4a36813d0b1651c426682f90515040e7bc850281eb1764164802500da011c04d87a700a31fd41af875501ea1fd41a680a10652014207ac5ad099e04dc08e80f50a0901462d687f50eaa0efc02881cd1ef215ec0a44051877e1d543fa834d1986014442a80f51eee047400f8067054d01461df85ad034207841c78c5d027a18046cf81c70a0a01441ab85830e1211f204dc09b00da0b2401280470fea1d542ec8103069a0ca43d3811c8207026c03682c9004a011c3fa83bf0bb2040c08dc1cd03c215ec3d3858a82070b2401280470fea01b43aa809b06720efc9e3810328da04f47c3947082071e9c04dc0470592)) (q (ReplayFast.packedGroup 6 0x2c00685b50bbe0b3c46888d3259e20cc3de872f0e6e1ccc010808d12ee073c0148cf119a60ea424680790072048495c40298b7e177c467892925961ebc0148199075e2274244887d29c6206c0f180c9029a196c343819c804301c41bf8595007616fc2ef88d1259e1ef439780150016003401b82cf0d2e16d42ec833b011a25dc0b58021010e4ae42b284bd026a02c40e14021806e002c006808d12ee00ec02d80710c3200541bf82cf067616542df85df11a24b3c3de88cf12524b2c1c583b303320ebc244887d29c6206c4218ff11bd201bc05080cd0192053432d8687058601440108144811b00dc038803b0b7e16542ef88cf25962a0431840878c32073c6784071806e1fbc6bf406f92524b2c2da848910fa538c40d80c702961b343af82231302080c12a80f480b7154c01b803b0b7e002c006801500b616541bf85df059e234434b92cf0d461ef439b8733039e16fc2ca85df119e24a45eb869b12f62eac61280a72ac6538c40d86d50ed9016e01b87ef186900de2a98bb9002a002c006806f06fe00ec2ca87b90b7e16d40cf85df11a24b3c3de872f010e0114a1784b100b623d42ab84cb25721754ab5813b026a06bc11980370652119452c405b977201c401d806f002a002c006805506fe0b3c2ca85bf0bbe234496787bd0e661cdc46a88a11a061a6c2588d471426016a043c6191a9101c62ec800b00de1ee43fd406f9aa21fac6a740539e2a03840b483b90b6a17643bf811d0f4e0f04a79846313e64d3425e847e807700ec3fa800b1aa500ee01d8595001603b40298013039e045c04685e1119e4b2c67c8ea726463c42029c0ed00760dfc30c8595001600542ec801300a617fc0e781ef022e02342f088d1259e1ef439784bd001600342da855306764ae42ab807902d604ec57a40538b2a002c0e78cf9034a3c4201dc03b0fea059201dc0ed001615fa01ac2290772242417c82a304520ee448481e9042a1cac17d8258802b021c01d806f013600543fa803500a631aa037c0710b2e01bc2df8087038200ea038c053006a2e4a037c00b006a2fb2029c087039e005601a80870076014c00a85bf01820cd41d188c1111620ac1b5806f00e231b2037c0870076005406088c1111620ac1b58053111224a43f5811a802b014c01a80870076002c00a8e1f1c7e31bc718859706d60df42de882b2aa223440b48a3f0bbe1dfc4ec8e3880a702ac0378053012e021c04a803a812f0e8c043803b066a16fc01a8beb00e3154c27f405380de02ac2df8071001600342da8035010e00ec70b81491c3a1754265859506fe171c04b8be11b1217842ab88cf11a2234ca8a803712524b3c41982d91c0608842a980790f9a1ef43df833122a2064439b869b00a502ae038800b006a021c01d8e1f1c620cd40378e470b2a171c5f683d3036e547a038c035010e00ec2dd854900e201bc05583350746230427f889117d6057c71740ab8a9201c403780ab010e00ec01a8a77012e2f847098d89271a38742f18595059e234446a869f0d364b3c45087bd0e66016e204805b019e07143b288e901dd033e14e860e815701c42a4800b001a021c01d8f3d024201bc05580c106e60cd41d1893c818300d468b401b86e6006a037c7eb00dd01c6037800b001a00d4043803b1c3e38c45f68373066a12a426288d111b621e4409906907a20d2414681b710e64bcc79e406f80e201bc005800d006a021c2ec85c712ee03045f481cb006a09dc043803b1c6a16440ca8e1a80df01c42a48035010e00ec5f4827700de178a055c087006a00ec5f081f317d501c600580351c8901be46d88131182386a01ac0710fea01c401a806f0b7e021c01d80ab019e1fbc11580d78b2a1a2c2f040cf919e2344494882b06d6043a055c087039e01c601a806f010e00ec03880cf059501c62a98070813b1cbc2b2407182b6039c01a806f010e00ec082807112ee175404a80710b8e25dc005800d0b6a1e046db82910aae12c401b807922b61c748c1407180e2025613788c080e31e0401483ad0b7e2b7475f859506fe0b3c2ef94bd2a1e233c46a80d70dae1b443b0882905221a7c2588605015601c404e809510120adc263812502a2044a0adc553006a01bc3c085bf010e00ec08282bb02b6177a082c7eb01cf00d40378781010e00ec0828c8d010e00ec01a85bf00de1e040738a3f1dfe002c00685d902c615240f34163810e00ec01a806f0f02039c34585e281cf236c40988c11d7901be01a8087007601bc2df950905aa233c468892910563ffc1b58b9680df069c03740cf919e234446d89291056204c7ff836b118231f2037c06f006a16fc043803b01ce058c2e3817305aa16540678c1309ba2f620b9c7eb00dd058e07385490416178c2ca87eb0685056e46788db1252204c7ff88c10e29039e46788db1252204c7ff88c1181901be0378087039e039a082c3ad0b2e0dac1be8835044a29c2037c035075a021c01d8b9b00de0dac41e8a5e81cf00d41d68087007601bc52f893510262304608408b82e6022c26440d786fe0eb446788d112524b3c3e787cd0f7a1efc36b86d10ec21cdc473409180161764130406f8db6309201ac0870076039c0b1806f006a04142e3809b0f72002c0488c9118ca235406b829110521162082c7f503e101be04381cf006b058c043803b01ce002c01a85c7036e) (q (ReplayFast.packedGroup 6 0x1fac02940d78fea014a067c4470946117a03fc0cf01ae01fc06c917881df4cc499940ed8152078201dc96708b601049684039a28605ec89b4035806a00ec1d68038806b0e8c1cf803481d70e4c43f40e981320142073c8df04bd036606b84232315035e067807f087210848bd407f887a10ec03f40cf84f6523421f8429251d033668e8d630db63602064c50b24c903060608759083a258a061c0750036021c03785a3106d03063ac80c1086210648bd40c1a2e2109493a40bf849e0b8a05ec7431a5d02de1d18ff68163132c26981468157117444540a7814e03640c481872259029e89e9209030a476a052cd511a4a352481b8c4c8117016c021880d011502763fa801a8137172c0df40038006049a04cc0031975025e0018edc812b000c6774091800639e2046c0031a59022e0018d1a8113000c6854087800635ea03ac0031af901c60018d6a80df000c62a405b8006355a029c0031af101460018bc28087000c6b0403b8006386201cc0031da500d60018e40804f1a5c3588027006900de31d93ca80631ed43db81ec8057000c798402984da06c401480ff086249fa014c43d147500968ab924701fa46b2010c0f72395006e0018d4c802f01f407c81012245005614a86a1014a0914a6d401380060222006cd3d00070094001400b84520e34061831b04ad000e00987f50006002c2df800d003600544918da0802b003400a80170025006e0018bf6802f171c2a48042802b000c0108e7a801b000c0068c74801700ec001c553000616fc01580030b7e006c0108029001a004c005859506fe0b3c2ef869711a2234c96788330f7a1cbc01b85c711ea00c426585ad0aae4ae4ab58121041201040a08017017a0054625833100f2064a00ac00d002a2e445cd82a5031900de00d80210052000c00585950b7e177c467892900261bec3fa8d3e801700345ce8c7900ea23d400581230bc5002e006855706620ea42df88cf11a64b2c494883315c21f34620875f05ba4e22001c01b0042003400980370b2e002c1a988f50006132c2ab85ad037a23442f184b103d500a601c85970052006c01080390b2e002c1a988f50006132c2ab85ad2a2a06f4a9f80e8808700542e382a107121ce42bc40298b7e00a2005c00b1872071c49d403980261fd40068c56806f0034005810a803700340108c97006e16fc2ef88d110560dac01b800d0042325c00d80390042003401b880b18b100e663f87f5192900de0108037001600340b083530b8e00ac2de8f130c3204fa01bc00d0016326430c8c9e8057165c014d10d0bbd00863f78013a8da00362a9802b004a0054005800d0042015401b83a3002600e416380288073004c0128bb4805700ac0e78013004a349201bc00b0026009469940218aa6008401b803900a20e8c0098025048600a62f188db1026010c67f4021806e00e402883a3004200ac00980250b8e01d47278821002a002c0068f3d026a0ca4014820304520efc00980250426090c14585e30d9a29c4467402180260094010854f1cdd008602885bf00720e8c01b802111b6204c02188d1259e004c0128da1078a004c012800b001a00541c98229139202ec69889e701d606d201cc02b039e00940098e5880571dcc0158013004a00dc0288ccd0b2a004c012803880a3004c012803b801639f201cc9bf1cd100de009802517ed00ae0098025017e39ea010c013004a28fc73740138016003400a8021066a00e40288029002616fc1d188c11112222c4488929259e22aca68875f0056165427f902d0416150439789772712132c0b382030a0d00ae01080131182224445582cb0042004c4608891115600ac1a190d080270054005800d00a200a4009803900aa00841b9819f007616540298977099617542ab80452a2a08cc01b844b1116092c9678471013a40b2029c595066a002c10588db10260f440888bc88077004c005800d002a00ac02a8021066a37c461c829504de0f4201cc02b002a002c006801300aa00841b9833504c600e42df83a311823cac444888b112224a496788ab29a228fc32d803b00a6165445f902d12061a1c3178733164a1b7a029c0130016003400a802100aa00ac01c85bf11822244455803b147e3c0404c83d2807700e42df83a3078a154c0454039866a002c01c803b0c32378c0298f028077002c78985bd00163c6c6f88153147d00e6005803a80571fac009c0210026230444888ab00720b2c4608891115616fc06b8c348053037c1114013805200ac0058021066a00e40098f291bde3c44029c2952a3e240a01cc0290072002c006839702660142014c02112ee00a4460889111561a2c2624051a5d20082014c5490b76008419a800b005230dc79481f3150a054c6f7402980420cd401c83c5001600340488029098a236c40983d1186e0a546f74039804200e42df88c1112222ac51f80511856047c78b4051807216fc01088c1112222ac51f8051005607fc19a83731e56222449494d10cb6223c414888b10f20094005800d002a17643dc9325077e014c6158b491a7e3bfc15a876309521b3c05b89f302421b8c16986370ffe08ba028c0390b7e00844608891115628fc4bb84c5036630aa01dcc2f0c3230e201bd03b006d00e60058d80806f0094005812f181100a60058117186d008601b87f50aa601c41bf86190b2a016c01b803b0b7e) (ReplayFast.packedGroup 6 0x1440e7807105620aa402184a700361fac03c8081002a005c085809122c6223c19f88290212031c78a8977081203b48bb4071802a074402880790102073c00b915900b7129c0214015839e074400d81d1039e014403c8081002e016c3f5810b00e2455c19f87df00ea127c1d18091111e20a408480c71e2a00544bb40718e3a016e0e884bc802b042c2a591570f4e456a006c16503a2014c0e8800d0fd6021a006c7df03a2016c0e7801b001a01440858075002a0224054808a801b073c0e88051002e042c19f818f01b21ee400d808d001a0c1444588a700b6014400b80fd096e010c03880750946028c045418f83a2014a0c6d25f24ce10d48b141618cc605820bcd22d294905ae6ac84ad1789059e21e81208287097427c80b98c0e02e400793328283173c099c5350f1a01fa092c78d016504868f9817724250406863843d21bd03ee08080fb086210bc8b34101a4be458c21b926881f7457c21e926081e34634212929481df34bc0fd8d5881db4f5c074d4a52836522448c40e38b9e4c2418f85f0818b0314940843f2509031621b84352555030e218843b250102f69359169084a499205cc60907f21142052c22907724b740d440a38546491a048c0c507920de404840978fbe01d2038c08900b6010c5fa808680df0ee411490e68057173c2ac9554802f00ac03784d7002e000c1468071012e074462680a31aa21f4c41f8927017202f41c680a4817b08a41dd81a106e252dc1ad40b9857a40dc69240a383a231340d087b10b52063c1ca92dd1a4a3a8c41d88a9014605043e340a3845206843d892dd2122351434b80a31a8d025e092802a80e300ac09280170342000c159802b03a201bc26b83ed0fe6315c697859d066a40dc6bf87db106e3602015c02b002e025c001406f80de1fcc038406f80e201bc3f68d7e80e301bc00b828d005601c404382290372014a037c01700061ee405c802b0026042c04680530fbe02a403780c28173005c0d080030fc21fcc0a181d10566353c6c080bd18ad02662fc8028812f03b40294017802e0262012c1af0041005e3f9816a801704940154003851a0204001800b00f2005c07880b9012e00948b1929922be10bc20c916728d6458204bc0e9012e0cfc09f800b00f2000c6a280e309e2313c2a8883081d3005c05c80e10f4e03ea071c0b901c3059c6b64097867e025c05c8081002e03c40058079071e07444ad80e122da235c89f80e307e234ec0aa809481c732ac0aa8d3681c3002c25684a71aa902e605c8097812e004c19f4097802e002c03c80030102458c25684a7012d037e46b80208173020400b80f1001601e4001855b01720cfc8b19165095a10e42108d5922ce458434082f48173156c040801701e2002c03c8003051a1d5405c802522ca545c2a5930f12ed02e63aa82c90ab6135c040801701e2002c17280b912ee173c265930f0d8613d205cc017001601e4040854b230612b409080b8802f17e400b40b9a322452c31b81f510a6213c48388eb0e7a17f4390867f23261e548c54017896e002e0018081051a002c074802b0452077c0f080ef097a0402005c5f90fe6050c0b582290006020414680170202075c06f83bf01c2038c00580b90fc208a412981790265002e012800b067d05e6a4b8eb125f504ce03f80c10ab65052080c1dd01760092001c10100061fcc6a741258fe6050a080c00306661fcc69f40f9826634d41988d2481e303c43f9801681e30a340c64017851a01e4078816b028608a4080818d03ae06bc0928191067e005c0bc818701f207f42ac817083230a34078814300f205ac114810103ae06bc092818d032203e40b88559261e510c6b6818709be005c06a879d225106460b58143051a03c403c82290202075c0d78125031a05ec2fb81fc82030a341df8101039a41642e8818d8026063207cc0f9227d0636001833f002d05f68dc9117087e46ea0b9d1890842460206acd6301aa32c20b6c703018105ae2368d4e8287050c6a74169a302464c20d917482cf1fcc038416583a2004a0b1c5cf046505860dd82ff27f1057e0d78a5c82b70014a0a40c98c460324931851724d9032628680c882b30204014406f825601ba0a9c42d2319054698880c0812b33c43f9809482930e544b4891e828b169427540278546009a09ac2a3026905061aa8158806f1bdc01b413f8fda004a09ac3b906b104ce19a83331a4504be31f825c81674f3426580b2824f01fc060855507f904763b88444823717e403f4113822a05b43bf93c081f702042568551128d029e089805080fb14b4298820c8043029c08e4017802e01f4010915681f303e488f4025804a03eca5f40a78236029a079cacd01e6442c8d04125a25e44cc07c911c8247262c9994121852a351208ec0a70ca605ec0bf9130811f023c08e817b030a44fa08fc6790cda030208ed1f123ba05fc899411b82f206040be913481df01440e780550055038e1df933101de038c17a90d282030efc46b93c681f7040407d91b281e703dc07991148027004c02840ab81564d2a08bc5ad0b460e1441592cf037a06b420585830535035e3fb80d68147028c7b641138fe62f12088c17f23c1043e69983351aa5042e00d8335011904161db8ffe81ff1004ac583fe81fb1f7c3f0805281eb07dc11f885111ee187206cc0d9010d00ae015801a81b3)))) (q (q (ReplayFast.packedGroup 6 0x16ac02895611e7a03ac99080590426019c19f85590041016600d805912ea0f5c269821f01c6181c33685f5024d0166984806b07ad014600d800300a200140358067131602c42aa85f080a3006c0288003045225d403782a304ea1564030814700b21fb403a40618036067c1c98055000601444ba806f04e6173c0328559045204ec01f825f00f609c40b785850f6a038c29c85350eba0c4403087aa80f7006c114825f0ab20194151836905b60b14185821502921d7415587aa80df0e4c114808b0276020a032c6770efe087a028c0030022134c08a8051043e1dfc00d85cf0ab214e2028c01b0b9e19dc33c853e8043502c01040358e060372009c5f502d9000e00d80150102019401a87f3072617e479e956100de000c015801300aa08a407c80510f324b4494c816b0319014600d80f90fe60e4c2d585f9004203ac79e85cf033e00a403f85330a5a1eac6a7954311be36b45e2828d0262358a01ac01b0006173c00a80810026074401a93d1295202c42fc8132806b006c00a805100ca0204009805501f217e401a40518036000c2e78065002a02040098393045207440cf80df08ae0474a3c804506e209e402881190996020a028c01b0b9e16ac0cf85f100a21632037c01b01fa074403787f319f101be00d87f3003601bc001802b002601540e88f3d01f233dc66d801b0b56356469f8d2f0b3e28d453f8f05012901be00d802b03a233dc00d806f00aa0744a0580150102004c1c985f901fa08a4038825704be0a3434b8cdb07ee03ba037c01b00aa0744a0580030b9e005404080130b56067c2fc80450432160c2258141295214e433a824b0245000e00d81d1002601544bb80fd000601bc0ae8d35096a348a037c0031a6612d4aa94003994e000c5d78ba7027a2e92001cca9194a000c09b8cb480cb004c02a833e80c717ac2c6405f8036156c1c98087008202ec09c40378fe6006a01ac02501e6029a019c5f5003500ae3f6801a8027006c3f68012802b17dc00d40138036004c79e83932ac202bc2d580eb077208a43f080150b9e0f5c03185590efe14ec238805f006a01940ba82a3051612e4a4b8028802b006c3f0839300263cf4ab0809304520ee402a81d112ee005401b8ec9051a0a8c044802b00660354083403783b600dc14140339ab2128c6b14015803601544bb87e10b56004c07582290772074400a807b244601bc145828d05461b34658815700663fd4444810f07a2354a044c825196200ce965953b1f56354a015cbb9174212d45da401584520e4c0098f3d0066021c0448dd500360e4c11495611e7a02bc3f0801504b20a8c01580690bf205ac04740878036156c0ba40338026006c1c995610066011e2fc801a80670304015806501d100ae1dc83930452067c4ba8027858602a200ac3b90452009c1288315264e0a0a009c01b033e08a41dc8393121207442d58013000a04ec05a803f00660104043825f0eba011c01580150f4a01b42fa93350181005600d83b90ab21dfc29d806d0cd60052036c099003500ae00d83e7061a15641b8858500560264030c63b09ed011e00d8041006600141dc804707ce044c2ac87ab0bf2005418a866b00d9005611480ad0029011e0028007077208a419393e70efa0234023804f803617d43c98150808f001404e8015806e011a009c01b01464efc2ad87f30026067c11483b90726242402a81d1002a215c04b84ed10ea00ac9e080610516199c027940b0121025e00d8799033e08a41dc8393121201540e8845b278201841458667009e00dc04b40158036156c1c98229033e02fc3d584fb002902fe1dc8319015301141b840a380361fcc009819f04520ee41c9890900aa074419383210f1e1df43c68369014a013ca05801b0bf205646ea84ed0123006c1c985ab033e028c12f404f803602ec05685f90531004e00d8393033e024400980a50ab61e9400ac5f902b1004e00d8091009e0ee402a8393045207442d5819f0b0a0da400080150ab613f4a0581350026022a00ac7b706d24d744c593bf002a0cac303878d0f2e1dfc04ed31101b9024600d804f00aa0e4c11481d11baa02442028645012d024600d84ed0ab63754027819f04520ee41c9890900aa16ac048809d05f6028e2f588de813b006c11483931baa01540e88097a816097a048c01b072607443f983152816247a027c01b033e08a41dc8393121202ec027825f015a1df404b809109da01142f5820c812f02949df83690b0d024611480450036156c1c980bb04be16ac04887a109de056400d85ab033e119c2f440918036156c2fc8346809f006c05d83930b56067c000804f1baa0724052855b2ae1023611480ad01ca19bc145408b845252ec97640898236006a043c1e905f21ac4380407580360e4c2d5819f0b9e02c42a680e680e33754315802880b700149af4053822e222a00dc0530fea006c0ef40558fea0754029405180ca4cda021c04300a2432c21f8f5480a310ec086404382023d6a01ac229040e0a0200dc00d03c1004e12f8643017d00360e8801300190056170832a801b0744028805b03a2073c006801b0216014403c8081002a005c8b1833f006a09a407e87fa806b0eec79e80bb00a216d40e787eb00aa1adc3e287df013a00d491284810122010444783d51052104a00dc1cf00e20ac40e8801b00860e8c04b404383a2) (q (ReplayFast.packedGroup 6 0x4e740dd401f809e0732007c44b089a07b4206801e800f001c0238021084a10a400a929c800f001c0238021252210ec0074021800e011c8be91870842003e00a80f0800f001c0238015001e461c21a929c801f0fbc0618152800f001c0108049005a003c01393d7248200bc0188411082a486423781bb10b2213c01a80610a3e017c0bb8479220647e48e0923527c6008c312860703f24ccc164898a806b00c42089219006613cc0bb91f880634f5c9208013005e4aac21d92a508ca015c2378031291225dc28792188063198c01780610b1a14b490c82ff0376217445a81770be647e48f192b4804f003c0038021009200bca37933f28ea0014a69802700d5003e010802d250a51d4906800f02ee47b2007c021250a19aca3a920d28de14249eb9239000e004c024802f001e00d4013922d08de1a14043863c804f01643c694f2801f0084942933f28de001c016927d0902030c02f815e800f0084024802d005e4f5c0039285247219aca37933f28ea0bd400791d3007649f4061802708a21a44018403b8e2e12e2003c96b00c2018c0338007000a4ccc11c860707fa4d6401d4049a1e2426c31f84f680634a1c135865f24fa03dc906804900ee05dc02d91ed010a0c748db4027805e009c291402d804245cc8ca863f28de4cfc00294150023017c0084021805e00848b98f670062463421c9187005a46648f1913900ba004c232805708de0134030858d0a5a05ec8a2405d8c92180c2008007000a25ac11c806c805b00c48c68439230e3d9c017802d08de14bc02b8675294a018c999800500cd015e009846502f100b6018918d0872461c7b3802f0e4200b4009846527ae454c026850900c216342968087228901364bb94890a1e4512016cf67005e4d0c8a6894f09ae00b489c896b00c2018a018c05900ba00ca010c015004210fc03c807300ee10f494e804d00c2439401793d7247a015c031806723ea001c0028177047200c47e2921480c7050c401405780c2142421f843d253a4394017801308ca1634916852d08de48540b081770e4247d48f192ae809b1c0c91e8659291225ac387941b242a11cc8eb92ad237a09ac042805a80674cd4207860702b5008621e867d018a00cc93e4009801202040238021254e10fc8c44021887210ec8cb4009804251bc2a080610166008433580810a820024009933f28ea0014a7994d300ae45d48a3842d02f6462489d8a3d02be1212010c7a5004210a40c492648043020402680210a8200242a58f731ee245a40b4818708ca44ec4bb82331289013605e818902e50026004944501160134031408b80f2029a031c009232645d4216918928de0024a35912b23261544335947500ca451c0bd8181227645a4958914f0972124499993d70e1a1c6c8ce815f22aa11bc12d8285223609ac11f8d8e80af10d40bf9475241d013602680098012152c0408057085205a49b0806312ed015e8c08185086a47bc097927680130024040919280134a5c20f808b084a4a0c93692a326be4d84a3f812f0012018c24891bf23ee4acc0bb9217102e509c91f805723b1022e20f8183250604bc8fb408986ee3caa01cc439087600e2043c72102c1016e02d814d029e0b9a02dc1e5100e200442f881f0422055406d4051806e356200dc01b009b016c99f401b809a25ac02284cb00c20144021858d0172100412e8005003501369b083fd02520ffc303804d00fd020e25380a680f7152c204928c80df01c40378bbc80eb034c5e2401b80a2006c0218007115901c62538bc480df129c6b1406d80c24d6200dc145003501ae0b1801a80cf03fc00d403b8076006a032c80f0035018e2c0801a80c3173c00d405f8aaa006a02ec55b003501662ac801a80a3169400d404f8ba2006a01fc1d3003500d6259801a806317bc00d40278bda006a012c5eb003500862f3801a8027169c00d40118036173c09240038c36006a000c01b0b56067c0e8822907260154001805100224ef400095611e7a03ac4ba80130772009a009c01b043e0cfc0b88607004a17d4200811e8003006c2d5839300224ef4028800300aa08a4010833f0002017c3d480128003006c1c98229033e0c2c10a81d1281600c4000819f04520ee41c98909026a097c05689110c8a01b2010c01b03a2014400893c10b560e4c9de800300aa08a40cf805901f20ee44848215007e008418b81a312ea01bc13a803504be17e40384035803616ac0cf803503da1a34116813b09aa018a01ac63b0c861eaa010c369000200c4192878d006a0e4c322802104bd00fe00d800300aa016407c8215077207440288011278216ac1c993bd0452156c02f803f06d2013c192403f8036000c0288703077216ac1c98011277a08a40cf80a5034602d401f806f04be17d415580c080b3006c2d5839300224ef40288003045201642ad805f0e06018402e821f0bea047a030d0751e96107c839405d80360ee42d5839300224ef40018229033e068c052897500de00fc12f85f5055603ea02cc01b03a2014400893c1072625dc0018229033e1c0c0648677043e0c5c83a907d0a1a3fb2008c01b00b2262c02a8003042603e419f821700ba019c035801100a225dc1c981d1033e03f42ad8021019201bc3c394df0f6a09c202cc01b00060174033805504260cfc1c981d12ac217dc01040518036000c02a839303a2) (ReplayFast.packedGroup 5 0xb61d1802b005a013c2d18020801325dc004805e8037152c04585090036017a01bc037009900be01b802e802f005c053405b8a32029a02ccf8d014d015e39380a680ab2814053404f9192029a020c0371d4d00f601b8f18804700dc6974019806e37ba005c293014d000602a8001007a00ac07e804f014e00dc7fd8103259637bc6f6888900164b5a000c3c50002075a001c92d126a117440989a28003029c01b80190082000466380fd19f204140158cf6800300dc00c823504c601840008057006e34fc09f8cf71e9a222c96788a7111222bc494881306f21eb41ce804113e2005481188dd0b921bec3af865b0ec61b3c4bb930f012a166c487902d0c5e0a7c30284470046016424b8407000614ec26088d706c2011c7da4059814e032c113819b014e032c06883f31012027c0674019814e00dc1d0801911124b2c7fd80fd00b2004c0aa84891a7e018403a4019806e0e848348d2f027e006469f8f4d0071006601b83a120d234bc09f80fd00c201d401b805b002600d479480191c89016e02d93ea80ab035c0eb8055006101860cf8060804f009c01482b3005900d6053803700690186159800080bf00dc02f405387be011c029405f80e2011c03d405d808e045a02dc0370199002e1e2800a808b00dc6864043806e3602020c03719d500f601b8cb0807300dc6bf4033806e315a018c0371a9d00b601b8dd6805300dc74c4027806e38b2012c0371919008601b8f0e803f00543d5401ba38e460a009c0371e21003e0a5875f0a1e01944bb4009a9121c3c00f400792520e8c2e487cf03c62562002c7a5000a0054023808100fd001602380150f4a00b4014801b000e11a4021800f29124cd400294c7008a00dc013801500de023a003c037004a003c00d89770a9600b40038453002a1e9402180290e061e4402280332912506c00484f908d61934037840325364a7c07a91b880130054047801302ce189c00491510042450200dc0150f4a006c016c00f238d004e01c802d2315003e02380370f3a1e443d2805b008a005404080290026010c03080312666181c01e84cb0466141c1fd8065022a003a01ec6070ca201bc00a8081008600a48819415080600f4020805d002a01f4047405d802a05f4003863303ee213c47595670cfe4612009c061002a004c040800500d211c4a63806f29e6120c0af808e80b700543d280810035016643e809b1e21015e07e8cf8809f00dc6b1404d9d32246c77f4049806e0aba01dc037192900d61498e44803700a400d807e801300248c940318c26258408e402f9e3232740258ed6805b04840c28110804f009427c402389462f12010c6550cfe))) (q (ReplayFast.packedGroup 3 0x25da003c5a30f5a0ddc0cb83a3009e038409690f71f4625e441a87350e62001a00cc0130046168c1bb819700ae00641d185c9011220e45a780b70afa012c36a862f11161c84050829e8033006401e802f13060e741468035003a010200bc0fd00860144000803f001a0e8c019801700b1004e272803b0e8600f2005c001001a00940008013009a00ac00580210052222c00a805d004d00a61ef8028804f0e8c01b400b807e00b4015801303420bdc11a80210e86008c01383390566002c02480aa809b000400983a3005a08d40d0804d05ee014402d85a1004e008a026c3a300a200a41998054805b00b4009c0fd0025) (q (ReplayFast.packedGroup 2 0xc009801900460ccc003804107760c3c004400381fa004400a8003000a0eec1ae8008800b014c02040038b4600141d185c90e86003c02780230ebe53440018044802300ac01c400f8b92022c1bb80110eaa008c0958335016e0e8c1bb8b4f111a20cc843800f031500460418005002a007c02380110036) (ReplayFast.packedGroup 0 0x4001803f0061000e000800d0016005c019800d01fa114c00a803f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35504 : (runProg 6 (evenMask 217) (s35504,get4 s35504 0) p35504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h12 h20 h36 h56 h64 h72 h76 h80 h84 h103 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35504 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z6276,(R u1 Z14 1)⟩,⟨Z929,(R (R Z4256 u20 20) u84 84),Z7335,Z929⟩,⟨(R Z1761 u100 100),(R (R Z4841 u72 72) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2500 49),Z5520,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3589,Z6514,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1195,(R Z4392 u103 103),Z7749,Z1195⟩,⟨Z1973,Z5146,Z1973,Z1973⟩,⟨(R u124 Z2659 124),Z5654,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z372,Z3842,Z6680,Z372⟩,⟨Z1381,Z4551,Z1381,Z1381⟩,⟨Z2185,(R (R Z5315 u20 20) u84 84),Z2185,Z2185⟩,⟨Z2872,(R Z5821 u103 103),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z575 12),(R Z4042 u72 72),Z6854,(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),(R Z4716 u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5414 u20 20) u56 56) u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,Z6054,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z6380,Z35⟩,⟨Z988,(R (R Z4287 u20 20) u84 84),Z7505,Z988⟩,⟨(R u36 Z1823 36),(R (R Z4876 u72 72) u103 103),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2519 113),(R Z5551 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3656,Z6558,Z261⟩,⟨Z1229,(R Z4438 u103 103),Z7800,Z1229⟩,⟨Z2032,(R (R Z5193 u20 20) u84 84),Z2032,Z2032⟩,⟨Z2754,Z5697,Z2754,Z2754⟩⟩,⟨⟨Z459,Z3876,Z6736,Z459⟩,⟨Z1407,Z4618,Z1407,Z1407⟩,⟨Z2219,(R (R Z5339 u20 20) u84 84),Z2219,Z2219⟩,⟨(R u49 Z2895 49),(R Z5858 u56 56),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4143,Z6890,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),(R Z5439 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3093 124),Z6106,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z6426,(R u65 Z70 65)⟩,⟨Z1116,Z4322,Z7618,Z1116⟩,⟨(R u36 Z1840 36),Z5071,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2552 113),Z5580,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3722,Z6594,(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z4472,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5226,Z2083,Z2083⟩,⟨Z2781,(R Z5731 u103 103),Z2781,Z2781⟩⟩,⟨⟨(R Z506 u76 76),(R Z3984 u72 72),Z6772,(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),Z4652,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,(R (R Z5361 u20 20) u84 84),Z2242,Z2242⟩,⟨(R u124 Z2973 124),Z5978,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4182,Z7022,(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z4793 u20 20) u72 72) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z5463,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3183,Z6150,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z6470,(R u65 Z125 65)⟩,⟨Z1147,(R Z4354 u56 56),Z7691,Z1147⟩,⟨Z1948,Z5093,Z1948,Z1948⟩,⟨(R u49 Z2589 49),Z5619,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3769,Z6632,Z343⟩,⟨Z1345,(R Z4524 u103 103),Z1345,Z1345⟩,⟨Z2153,Z5279,Z2153,Z2153⟩,⟨Z2817,(R Z5794 u103 103),Z2817,Z2817⟩⟩,⟨⟨Z551,(R Z4008 u72 72),Z6830,Z551⟩,⟨(R u93 Z1491 93),(R Z4680 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,Z6006,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4212,Z7182,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4815 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5492,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6212,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6350,(R u65 Z21 65)⟩,⟨Z934,(R (R Z4262 u20 20) u84 84),Z7346,Z934⟩,⟨(R u36 Z1770 36),(R Z4848 u72 72),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2507 113),Z5526,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z6536,(R u65 Z221 65)⟩,⟨Z1199,(R Z4405 u56 56),Z7760,Z1199⟩,⟨Z1983,Z5163,Z1983,Z1983⟩,⟨(R u49 Z2687 49),(R Z5659 u56 56),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3850,Z6692,(R Z378 u16 16)⟩,⟨Z1385,Z4595,Z1385,Z1385⟩,⟨Z2189,(R (R Z5321 u20 20) u84 84),Z2189,Z2189⟩,⟨Z2876,(R Z5826 u103 103),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z585 12),(R Z4047 u72 72),Z6861,(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),Z4730,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z5420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6068,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z6392,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4298 u20 20) u56 56) u84 84),Z7539,(R u93 Z1070 93)⟩,⟨(R u36 Z1827 36),(R (R Z4882 u72 72) u103 103),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2524 49),Z5557,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z3675,Z6570,Z268⟩,⟨(R (R Z1248 u72 72) u84 84),Z4450,Z7810,(R (R Z1248 u72 72) u84 84)⟩,⟨Z2039,(R (R Z5197 u20 20) u84 84),Z2039,Z2039⟩,⟨Z2768,Z5707,Z2768,Z2768⟩⟩,⟨⟨Z465,Z3880,Z6745,Z465⟩,⟨Z1411,(R Z4624 u103 103),Z1411,Z1411⟩,⟨Z2224,(R (R Z5345 u20 20) u84 84),Z2224,Z2224⟩,⟨(R u113 Z2934 113),(R Z5871 u56 56),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4154,Z6952,(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z4776 u72 72) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),Z5445,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3098 124),Z6122,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,Z6434,(R u1 Z90 1)⟩,⟨Z1128,Z4333,Z7636,Z1128⟩,⟨Z1894,(R (R Z5075 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u113 Z2556 113),Z5587,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3737,Z6604,Z302⟩,⟨Z1307,Z4490,Z1307,Z1307⟩,⟨Z2107,Z5233,Z2107,Z2107⟩,⟨Z2785,Z5738,Z2785,Z2785⟩⟩,⟨⟨(R Z511 u76 76),(R Z3991 u72 72),Z6798,(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),(R Z4657 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),(R (R Z5366 u20 20) u84 84),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2979,Z5986,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z758 80),Z4187,Z7099,(R u80 Z758 80)⟩,⟨(R Z1627 u16 16),(R (R (R Z4798 u20 20) u72 72) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2396 45),Z5476,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3211,Z6178,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3533,Z6478,(R u65 Z129 65)⟩,⟨Z1158,Z4365,Z7706,Z1158⟩,⟨Z1956,Z5109,Z1956,Z1956⟩,⟨(R u113 Z2603 113),(R (R Z5628 u56 56) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3793,Z6640,(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,Z4532,Z1353,Z1353⟩,⟨Z2159,(R Z5286 u103 103),Z2159,Z2159⟩,⟨Z2831,(R Z5798 u56 56),Z2831,Z2831⟩⟩,⟨⟨Z557,(R (R Z4019 u72 72) u103 103),Z6837,Z557⟩,⟨(R u93 Z1495 93),Z4691,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),(R (R Z5397 u20 20) u84 84),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,Z6014,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4226,Z7240,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4822 u56 56) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),Z5501,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3300 128),Z6224,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z6360,(R u65 Z25 65)⟩,⟨Z962,(R (R Z4268 u20 20) u84 84),Z7370,Z962⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z4855 u56 56) u72 72),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2511 113),Z5533,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3618,Z6542,Z244⟩,⟨Z1204,Z4418,Z7771,Z1204⟩,⟨Z1990,(R Z5171 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z5674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3855,Z6713,(R u1 Z415 1)⟩,⟨Z1394,Z4603,Z1394,Z1394⟩,⟨Z2203,(R (R Z5326 u20 20) u84 84),Z2203,Z2203⟩,⟨(R u128 Z2880 128),(R (R Z5834 u56 56) u103 103),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4126 u20 20) u84 84),Z6866,(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1533 93),(R Z4753 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),Z5425,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6078,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,Z6408,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R Z4308 u20 20) u84 84),Z7544,(R u93 Z1083 93)⟩,⟨(R u36 Z1831 36),(R (R Z4894 u56 56) u72 72),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2528 49),(R Z5565 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3684,Z6576,Z282⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4455 u56 56),Z7825,(R (R Z1253 u72 72) u84 84)⟩,⟨(R u36 Z2048 36),(R (R (R Z5204 u20 20) u56 56) u84 84),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2773,Z5720,Z2773,Z2773⟩⟩,⟨⟨Z478,Z3884,Z6753,Z478⟩,⟨(R u12 Z1416 12),(R (R Z4635 u56 56) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2233,(R (R Z5350 u20 20) u84 84),Z2233,Z2233⟩,⟨Z2952,Z5958,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z710 80),(R Z4160 u103 103),Z6975,(R u80 Z710 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z4784 u20 20) u72 72) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z5452,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6134,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z6454,(R u1 Z101 1)⟩,⟨Z1137,(R Z4340 u103 103),Z7660,Z1137⟩,⟨(R Z1920 u103 103),(R (R Z5081 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2575,Z5596,Z2575,Z2575⟩⟩,⟨⟨Z307,Z3759,Z6612,Z307⟩,⟨Z1327,(R Z4500 u56 56),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5247,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,Z5745,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z516 12),(R Z3995 u72 72),Z6811,(R u12 Z516 12)⟩,⟨(R u29 Z1483 29),Z4666,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R (R Z5371 u20 20) u84 84),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨(R u124 Z2986 124),Z5994,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4194,Z7120,(R u80 Z807 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z4802 u72 72),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),(R Z5481 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3237,Z6193,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3546,Z6494,(R u12 Z146 12)⟩,⟨Z1175,Z4370,Z7733,Z1175⟩,⟨Z1962,Z5118,Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z5636,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,Z3800,Z6656,Z356⟩,⟨Z1357,(R Z4538 u56 56),Z1357,Z1357⟩,⟨Z2176,(R Z5294 u56 56),Z2176,Z2176⟩,⟨(R Z2837 u103 103),Z5805,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4024 u72 72),Z6842,(R Z561 u76 76)⟩,⟨(R u93 Z1499 93),Z4702,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R (R Z5403 u20 20) u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3028 124),Z6022,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4237 u56 56),Z7265,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1723 36),(R Z4827 u72 72),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5508,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3305 128),Z6254,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,Z6368,(R u65 Z29 65)⟩,⟨(R Z983 u84 84),(R (R Z4272 u20 20) u84 84),Z7383,(R Z983 u84 84)⟩,⟨(R u36 Z1819 36),(R Z4869 u72 72),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2515 113),Z5537,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z256,Z3639,Z6550,Z256⟩,⟨(R (R Z1224 u20 20) u56 56),Z4427,Z7789,(R (R Z1224 u20 20) u56 56)⟩,⟨Z2001,Z5177,Z2001,Z2001⟩,⟨Z2742,(R (R Z5683 u56 56) u103 103),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z6724,(R u65 Z441 65)⟩,⟨Z1402,(R Z4607 u56 56),Z1402,Z1402⟩,⟨Z2210,(R (R Z5334 u20 20) u84 84),Z2210,Z2210⟩,⟨(R u128 Z2884 128),(R Z5849 u56 56),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4134,Z6875,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1552,(R Z4763 u72 72),Z1552,Z1552⟩,⟨(R u45 Z2334 45),Z5432,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6086,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z6416,(R u65 Z66 65)⟩,⟨Z1107,Z4314,Z7592,Z1107⟩,⟨(R u36 Z1835 36),(R Z4903 u72 72),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2532 49),Z5571,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3710,Z6584,Z292⟩,⟨(R u29 Z1266 29),Z4466,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5213,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2777,(R Z5725 u103 103),Z2777,Z2777⟩⟩,⟨⟨Z502,(R Z3979 u72 72),Z6759,Z502⟩,⟨(R u124 Z1443 124),(R Z4646 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2238,(R (R (R Z5355 u20 20) u84 84) u103 103),Z2238,Z2238⟩,⟨Z2965,Z5966,Z2965,Z2965⟩⟩,⟨⟨Z724,Z4171,Z7009,Z724⟩,⟨(R u93 Z1590 93),(R (R (R Z4788 u20 20) u72 72) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z5457,Z2382,Z2382⟩,⟨Z3158,Z6140,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,Z6462,(R u65 Z115 65)⟩,⟨Z1143,Z4349,Z7664,Z1143⟩,⟨Z1940,(R (R Z5086 u20 20) u84 84),Z1940,Z1940⟩,⟨(R u49 Z2579 49),(R Z5604 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3763,Z6620,Z320⟩,⟨Z1336,Z4511,Z1336,Z1336⟩,⟨Z2144,Z5259,Z2144,Z2144⟩,⟨Z2806,Z5752,Z2806,Z2806⟩⟩,⟨⟨(R u12 Z522 12),(R Z3999 u72 72),Z6821,(R u12 Z522 12)⟩,⟨(R u93 Z1487 93),Z4670,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2274 124),(R (R (R Z5386 u20 20) u56 56) u84 84),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2990,Z6001,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4203,Z7156,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u80 Z1649 80),(R Z4811 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2435,(R Z5486 u103 103),Z2435,Z2435⟩,⟨(R u128 Z3292 128),Z6202,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3564,Z6504,(R u36 (R u12 Z159 12) 36)⟩,⟨Z1182,Z4380,Z7741,Z1182⟩,⟨Z1968,Z5136,Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z5645,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z3820,Z6664,Z363⟩,⟨Z1368,Z4547,Z1368,Z1368⟩,⟨Z2180,(R Z5309 u56 56),Z2180,Z2180⟩,⟨(R u128 Z2868 128),(R Z5812 u56 56),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4032 u72 72),Z6849,(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z4707,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z5408 u20 20) u56 56) u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3032 124),Z6038,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4247,Z7278,(R Z907 u20 20)⟩,⟨Z1755,(R Z4836 u72 72),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5513 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3310 128),Z6268,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6278,(R u1 Z18 1)⟩,⟨(R Z931 u84 84),(R (R Z4258 u20 20) u84 84),Z7341,(R Z931 u84 84)⟩,⟨(R Z1762 u100 100),(R Z4842 u72 72),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2502 49),Z5521,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3591,Z6524,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1196,Z4394,Z7752,Z1196⟩,⟨Z1974,Z5147,Z1974,Z1974⟩,⟨(R u124 Z2665 124),(R Z5655 u103 103),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z374 u16 16),Z3843,Z6682,(R Z374 u16 16)⟩,⟨Z1382,Z4552,Z1382,Z1382⟩,⟨Z2186,(R (R Z5316 u20 20) u84 84),Z2186,Z2186⟩,⟨Z2873,(R Z5822 u103 103),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z579 12),(R Z4043 u72 72),Z6856,(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),(R Z4717 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R (R Z5417 u20 20) u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z6056,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,Z6382,(R u1 Z36 1)⟩,⟨Z1042,(R (R Z4294 u20 20) u84 84),Z7514,Z1042⟩,⟨(R u36 Z1824 36),(R (R Z4877 u72 72) u103 103),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2521 113),Z5552,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3661,Z6560,Z262⟩,⟨Z1231,Z4442,Z7801,Z1231⟩,⟨Z2034,(R (R Z5194 u20 20) u84 84),Z2034,Z2034⟩,⟨(R Z2757 u56 56),Z5700,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u12 Z460 12),Z3877,Z6737,(R u12 Z460 12)⟩,⟨Z1408,Z4619,Z1408,Z1408⟩,⟨Z2220,(R (R Z5340 u20 20) u84 84),Z2220,Z2220⟩,⟨(R u49 Z2907 49),(R Z5859 u56 56),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4146,Z6893,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z4769 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),Z5441,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6114,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,Z6428,(R u65 Z71 65)⟩,⟨Z1117,Z4325,Z7633,Z1117⟩,⟨(R u36 Z1843 36),Z5072,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2553 113),(R Z5582 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3724,Z6596,(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),Z4478,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z5227 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,(R Z5734 u56 56),Z2782,Z2782⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z3986 u20 20) u72 72) u84 84),Z6773,(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),Z4654,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,(R (R Z5362 u20 20) u84 84),Z2243,Z2243⟩,⟨(R u124 Z2975 124),Z5980,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4183,Z7055,(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),(R (R (R Z4794 u20 20) u72 72) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2393 45),(R Z5473 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3195 128),Z6154,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,Z6472,(R u65 Z126 65)⟩,⟨Z1148,(R Z4355 u56 56),Z7698,Z1148⟩,⟨Z1949,(R Z5098 u56 56),Z1949,Z1949⟩,⟨(R u49 Z2590 49),(R Z5621 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3771,Z6634,(R Z347 u72 72)⟩,⟨Z1347,Z4526,Z1347,Z1347⟩,⟨Z2156,(R Z5281 u56 56),Z2156,Z2156⟩,⟨Z2820,(R Z5795 u103 103),Z2820,Z2820⟩⟩,⟨⟨Z554,(R Z4016 u72 72),Z6831,Z554⟩,⟨(R u93 Z1492 93),Z4686,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3012,Z6008,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4218,Z7207,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4817 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5493,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6214,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,Z6352,(R u65 Z22 65)⟩,⟨Z936,(R (R Z4263 u20 20) u84 84),Z7351,Z936⟩,⟨Z1791,(R Z4850 u72 72),Z1791,Z1791⟩,⟨(R u113 Z2508 113),(R Z5528 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,Z6538,(R u65 Z227 65)⟩,⟨Z1200,(R Z4406 u56 56),Z7761,Z1200⟩,⟨Z1984,Z5164,Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z5661,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3852,Z6694,(R Z379 u16 16)⟩,⟨Z1388,Z4596,Z1388,Z1388⟩,⟨Z2197,(R (R Z5322 u20 20) u84 84),Z2197,Z2197⟩,⟨(R u128 Z2877 128),(R Z5827 u103 103),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4048 u72 72),Z6863,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),Z4731,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z5422,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3081 124),Z6070,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3397,Z6396,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4299 u20 20) u56 56) u84 84),Z7540,(R u93 Z1076 93)⟩,⟨(R u36 Z1828 36),(R (R Z4885 u56 56) u72 72),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2525 49),Z5558,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z269,Z3677,Z6572,Z269⟩,⟨(R (R Z1250 u72 72) u84 84),Z4451,Z7818,(R (R Z1250 u72 72) u84 84)⟩,⟨(R u36 Z2041 36),(R (R Z5199 u20 20) u84 84),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2769,(R Z5717 u103 103),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),Z3881,Z6746,(R u12 Z471 12)⟩,⟨Z1412,(R Z4630 u103 103),Z1412,Z1412⟩,⟨Z2229,(R (R Z5346 u20 20) u84 84),Z2229,Z2229⟩,⟨(R u113 Z2939 113),Z5875,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4156,Z6960,(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z4780 u56 56) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z5448,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3102 124),Z6126,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,Z6436,(R u1 Z91 1)⟩,⟨Z1133,Z4334,Z7637,Z1133⟩,⟨(R u109 Z1905 109),(R (R Z5076 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),Z5589,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z304,Z3741,Z6606,Z304⟩,⟨Z1321,Z4494,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5238,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,(R Z5739 u56 56),Z2786,Z2786⟩⟩,⟨⟨Z512,(R Z3992 u72 72),Z6799,Z512⟩,⟨(R u29 Z1474 29),(R Z4658 u56 56),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R (R Z5367 u20 20) u84 84),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨(R u124 Z2983 124),Z5988,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4188,Z7107,(R u80 Z759 80)⟩,⟨(R Z1628 u64 64),(R Z4799 u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2397 45),(R Z5477 u56 56),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3232 u64 64),Z6180,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z6482,(R u65 Z130 65)⟩,⟨Z1167,Z4366,Z7710,Z1167⟩,⟨Z1957,(R Z5111 u56 56),Z1957,Z1957⟩,⟨(R u113 Z2604 113),(R Z5630 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3794,Z6644,(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,Z4534,Z1354,Z1354⟩,⟨Z2170,(R (R Z5288 u56 56) u103 103),Z2170,Z2170⟩,⟨(R Z2834 u103 103),Z5800,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z558,(R (R Z4020 u72 72) u103 103),Z6839,Z558⟩,⟨(R u93 Z1496 93),(R Z4694 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R Z5398 u20 20) u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3022 u60 60),Z6016,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4230,Z7241,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4824 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5502,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6246,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z6362,(R u65 Z26 65)⟩,⟨Z979,(R (R Z4269 u20 20) u84 84),Z7377,Z979⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z4857 u72 72),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2512 113),(R Z5534 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3619,Z6544,Z247⟩,⟨Z1209,Z4419,Z7776,Z1209⟩,⟨Z1996,Z5173,Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z5676 u56 56),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,Z3857,Z6719,Z429⟩,⟨Z1395,Z4604,Z1395,Z1395⟩,⟨Z2204,(R (R Z5327 u20 20) u84 84),Z2204,Z2204⟩,⟨(R u128 Z2881 128),(R Z5837 u103 103),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4128 u20 20) u84 84),Z6867,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1534 93),(R Z4754 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R Z5427 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3086 124),Z6080,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z6410,(R u65 Z63 65)⟩,⟨Z1091,(R (R Z4310 u20 20) u84 84),Z7547,Z1091⟩,⟨(R u36 Z1832 36),(R Z4896 u72 72),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2529 49),Z5566,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z283,Z3703,Z6578,Z283⟩,⟨Z1254,(R Z4456 u56 56),Z7828,Z1254⟩,⟨Z2070,(R (R Z5206 u20 20) u84 84),Z2070,Z2070⟩,⟨Z2774,(R Z5721 u56 56),Z2774,Z2774⟩⟩,⟨⟨Z491,Z3885,Z6756,Z491⟩,⟨(R u12 Z1419 12),(R (R Z4636 u56 56) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,(R (R Z5351 u20 20) u84 84),Z2235,Z2235⟩,⟨Z2953,Z5960,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z711 80),Z4162,Z6984,(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z4785 u20 20) u72 72) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z5453,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6136,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,Z6456,(R u1 Z102 1)⟩,⟨Z1139,Z4343,Z7661,Z1139⟩,⟨Z1924,(R (R Z5082 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u49 Z2576 49),Z5597,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z3760,Z6614,Z308⟩,⟨Z1328,Z4506,Z1328,Z1328⟩,⟨(R u109 Z2122 109),(R Z5254 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2803,Z5746,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z517 12),(R Z3996 u72 72),Z6813,(R u12 Z517 12)⟩,⟨(R u93 Z1484 93),Z4667,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R (R Z5372 u20 20) u84 84),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨(R u124 Z2987 124),Z5996,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4196,Z7132,(R u80 Z813 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z4804 u72 72),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),(R Z5482 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3242 128),Z6194,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3547,Z6496,(R u36 (R u12 Z150 12) 36)⟩,⟨Z1179,Z4373,Z7734,Z1179⟩,⟨Z1963,Z5120,Z1963,Z1963⟩,⟨(R u113 Z2614 113),Z5637,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3810,Z6658,Z357⟩,⟨Z1358,(R Z4539 u56 56),Z1358,Z1358⟩,⟨Z2177,Z5296,Z2177,Z2177⟩,⟨(R Z2838 u103 103),Z5806,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4026 u72 72),Z6843,(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z4703,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z5404 u20 20) u56 56) u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3029 124),Z6024,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z883,(R Z4238 u56 56),Z7272,Z883⟩,⟨Z1729,(R (R Z4830 u72 72) u103 103),Z1729,Z1729⟩,⟨(R u128 Z2478 128),Z5509,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6256,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,Z6374,(R u65 Z31 65)⟩,⟨(R Z984 u84 84),(R (R Z4278 u20 20) u84 84),Z7390,(R Z984 u84 84)⟩,⟨(R u36 Z1820 36),(R (R Z4872 u56 56) u72 72),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2516 113),(R Z5538 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z258,Z3644,Z6552,Z258⟩,⟨(R Z1225 u56 56),Z4433,Z7797,(R Z1225 u56 56)⟩,⟨Z2002,(R Z5188 u56 56),Z2002,Z2002⟩,⟨Z2743,(R Z5685 u103 103),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z6729,(R u65 Z446 65)⟩,⟨Z1403,(R Z4608 u56 56),Z1403,Z1403⟩,⟨Z2211,(R (R Z5335 u20 20) u84 84),Z2211,Z2211⟩,⟨Z2885,Z5852,Z2885,Z2885⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4138,Z6876,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,(R (R Z4764 u56 56) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z5434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6090,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,Z6418,(R u65 Z67 65)⟩,⟨Z1108,Z4315,Z7605,Z1108⟩,⟨(R u36 Z1836 36),(R (R Z5057 u20 20) u84 84),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2549 113),(R Z5573 u56 56),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z3716,Z6586,Z293⟩,⟨Z1278,Z4467,Z1278,Z1278⟩,⟨(R (R Z2080 u72 72) u103 103),Z5216,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2778,(R Z5727 u103 103),Z2778,Z2778⟩⟩,⟨⟨Z503,(R Z3980 u72 72),Z6762,Z503⟩,⟨(R u124 Z1446 124),(R Z4647 u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2239,(R (R Z5356 u20 20) u84 84),Z2239,Z2239⟩,⟨(R Z2967 u60 60),Z5968,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4174 u56 56),Z7010,(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z4790 u20 20) u72 72) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z5459,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3180 u64 64),Z6142,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,Z6464,(R u65 Z116 65)⟩,⟨Z1144,Z4350,Z7665,Z1144⟩,⟨Z1943,(R (R Z5087 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u49 Z2586 49),Z5607,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z321,Z3764,Z6622,Z321⟩,⟨Z1341,Z4520,Z1341,Z1341⟩,⟨Z2150,(R Z5264 u56 56),Z2150,Z2150⟩,⟨Z2807,(R Z5789 u103 103),Z2807,Z2807⟩⟩,⟨⟨Z524,(R Z4002 u72 72),Z6822,Z524⟩,⟨(R u93 Z1488 93),Z4671,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2280 124),(R (R Z5388 u20 20) u84 84),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2991,Z6002,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4206,Z7177,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z4812 u72 72),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R Z2456 u64 64),(R Z5487 u103 103),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3293 128),Z6206,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3566,Z6506,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1187,Z4386,Z7742,Z1187⟩,⟨Z1969,Z5139,Z1969,Z1969⟩,⟨Z2626,(R Z5648 u56 56),Z2626,Z2626⟩⟩,⟨⟨Z365,Z3821,Z6666,Z365⟩,⟨Z1369,Z4548,Z1369,Z1369⟩,⟨Z2182,Z5312,Z2182,Z2182⟩,⟨Z2869,(R Z5813 u56 56),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4033 u56 56) u72 72),Z6850,(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),Z4708,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R (R Z5410 u20 20) u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3033 124),Z6046,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z908,Z4250,Z7285,Z908⟩,⟨Z1756,(R Z4837 u72 72),Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z5514,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3314 128),Z6270,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z6280,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R (R Z4259 u20 20) u84 84),Z7344,(R Z932 u84 84)⟩,⟨Z1763,(R (R Z4845 u56 56) u72 72),Z1763,Z1763⟩,⟨(R u49 Z2505 49),Z5523,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,Z6533,(R u1 Z195 1)⟩,⟨Z1197,Z4398,Z7754,Z1197⟩,⟨Z1975,Z5158,Z1975,Z1975⟩,⟨(R (R Z2677 u84 84) u100 100),Z5656,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z375 u16 16),Z3845,Z6684,(R Z375 u16 16)⟩,⟨Z1383,(R Z4592 u103 103),Z1383,Z1383⟩,⟨Z2187,(R (R Z5318 u20 20) u84 84),Z2187,Z2187⟩,⟨(R u128 Z2874 128),(R Z5823 u103 103),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4044 u72 72),Z6857,(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),(R Z4718 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z5418,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z6062,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z6384,(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R (R Z4295 u20 20) u84 84),Z7523,(R u29 Z1044 29)⟩,⟨(R u36 Z1825 36),(R (R (R Z4879 u56 56) u72 72) u103 103),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2522,Z5553,Z2522,Z2522⟩⟩,⟨⟨Z263,Z3665,Z6562,Z263⟩,⟨Z1236,Z4444,Z7803,Z1236⟩,⟨(R u36 Z2035 36),(R (R Z5195 u20 20) u84 84),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2763,(R Z5703 u56 56),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z462 12),Z3878,Z6740,(R u12 Z462 12)⟩,⟨Z1409,(R Z4621 u103 103),Z1409,Z1409⟩,⟨Z2222,(R (R Z5341 u20 20) u84 84),Z2222,Z2222⟩,⟨(R u113 Z2928 113),Z5862,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4147,Z6894,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z4771 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z5442,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6118,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z6430,Z88⟩,⟨Z1119,Z4326,Z7634,Z1119⟩,⟨Z1871,(R (R Z5073 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R Z5583 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3733,Z6601,(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4482 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2090 45),Z5229,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2783,Z5736,Z2783,Z2783⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z3988 u20 20) u72 72) u84 84),Z6774,(R Z508 u76 76)⟩,⟨(R u29 Z1471 29),Z4655,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2246 12),(R (R Z5364 u20 20) u84 84),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z2976 124),Z5982,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4184,Z7087,(R u80 Z756 80)⟩,⟨Z1606,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u84 84),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z5474,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3198 128),Z6156,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z6474,(R u65 Z127 65)⟩,⟨Z1154,(R Z4356 u56 56),Z7703,Z1154⟩,⟨Z1951,Z5101,Z1951,Z1951⟩,⟨(R u49 Z2591 49),Z5623,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3773,Z6636,(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z4528,Z1348,Z1348⟩,⟨Z2157,Z5283,Z2157,Z2157⟩,⟨Z2822,Z5796,Z2822,Z2822⟩⟩,⟨⟨Z555,(R (R Z4017 u72 72) u103 103),Z6832,Z555⟩,⟨(R u93 Z1493 93),Z4687,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3016,Z6010,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4222 u103 103),Z7227,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4818 u72 72) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5494,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 Z3298 128),Z6218,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z6354,(R u65 Z23 65)⟩,⟨(R Z959 u20 20),(R (R Z4264 u20 20) u84 84),Z7357,(R Z959 u20 20)⟩,⟨Z1811,(R (R Z4851 u72 72) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2509 113),Z5530,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,Z6540,(R u65 Z232 65)⟩,⟨Z1201,(R Z4408 u56 56),Z7769,Z1201⟩,⟨Z1987,(R (R Z5168 u56 56) u103 103),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z5672 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3853,Z6696,(R u1 Z408 1)⟩,⟨Z1389,Z4597,Z1389,Z1389⟩,⟨Z2198,(R (R (R Z5323 u20 20) u56 56) u84 84),Z2198,Z2198⟩,⟨Z2878,(R Z5830 u103 103),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4123,Z6864,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1531 93),Z4732,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),(R Z5423 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6074,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,Z6402,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4300 u20 20) u56 56) u84 84),Z7542,(R u93 Z1077 93)⟩,⟨(R u36 Z1829 36),(R Z4887 u72 72),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2526 49),(R (R Z5562 u56 56) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z270,Z3679,Z6573,Z270⟩,⟨(R Z1251 u72 72),Z4452,Z7823,(R Z1251 u72 72)⟩,⟨(R u36 Z2043 36),(R (R Z5202 u20 20) u84 84),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2770,Z5718,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z472 12),Z3882,Z6748,(R u12 Z472 12)⟩,⟨Z1413,(R Z4632 u103 103),Z1413,Z1413⟩,⟨Z2230,(R (R Z5347 u20 20) u84 84),Z2230,Z2230⟩,⟨Z2942,Z5954,Z2942,Z2942⟩⟩,⟨⟨(R Z695 u16 16),(R Z4158 u103 103),Z6971,(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),(R Z4782 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z5449,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6128,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z6440,(R u1 Z92 1)⟩,⟨Z1134,Z4336,Z7644,Z1134⟩,⟨(R u109 Z1906 109),(R (R Z5077 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2558 113),(R Z5590 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z305,Z3756,Z6608,Z305⟩,⟨Z1322,Z4496,Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z5243 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z5741,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z513 12),(R Z3993 u72 72),Z6801,(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),(R Z4659 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u36 Z2253 36),(R (R Z5368 u20 20) u84 84),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u124 Z2984 124),Z5990,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z776,(R (R Z4190 u20 20) u84 84),Z7110,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4800 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2398 45),Z5479,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),Z6186,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z6484,Z139⟩,⟨Z1169,Z4367,Z7716,Z1169⟩,⟨Z1960,Z5113,Z1960,Z1960⟩,⟨(R u113 Z2605 113),(R Z5631 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3795,Z6648,(R Z352 u103 103)⟩,⟨Z1355,Z4535,Z1355,Z1355⟩,⟨Z2171,(R Z5291 u103 103),Z2171,Z2171⟩,⟨Z2835,Z5801,Z2835,Z2835⟩⟩,⟨⟨(R Z559 u76 76),(R Z4022 u72 72),Z6840,(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),(R Z4695 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5399 u20 20) u56 56) u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3023 u60 60),Z6018,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4234,Z7252,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4825 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),(R Z5504 u56 56),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6252,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z6364,(R u65 Z27 65)⟩,⟨Z980,(R (R Z4270 u20 20) u84 84),Z7378,Z980⟩,⟨(R Z1815 u100 100),(R Z4858 u72 72),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2513 113),Z5535,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z250,Z3620,Z6546,Z250⟩,⟨Z1215,Z4422,Z7777,Z1215⟩,⟨Z1998,(R Z5174 u56 56),Z1998,Z1998⟩,⟨Z2731,Z5678,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z6720,(R u65 Z434 65)⟩,⟨Z1400,(R Z4605 u56 56),Z1400,Z1400⟩,⟨Z2206,(R (R Z5328 u20 20) u84 84),Z2206,Z2206⟩,⟨Z2882,Z5845,Z2882,Z2882⟩⟩,⟨⟨Z618,Z4130,Z6869,Z618⟩,⟨(R u93 Z1535 93),(R Z4757 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z5429,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3087 124),Z6082,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z6412,(R u65 Z64 65)⟩,⟨Z1095,(R (R Z4312 u20 20) u84 84),Z7552,Z1095⟩,⟨(R u36 Z1833 36),(R (R Z4899 u56 56) u72 72),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2530 49),(R Z5568 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3704,Z6580,Z290⟩,⟨(R u29 Z1255 29),Z4462,Z7834,(R u29 Z1255 29)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5207 u20 20) u84 84),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2775,Z5723,Z2775,Z2775⟩⟩,⟨⟨Z492,Z3886,Z6757,Z492⟩,⟨(R u12 Z1425 12),(R Z4643 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2236,(R (R Z5352 u20 20) u84 84),Z2236,Z2236⟩,⟨Z2963,Z5962,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z712 80),Z4164,Z6994,(R u80 Z712 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z4786 u20 20) u72 72) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z5455,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6137,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,Z6458,(R u1 Z103 1)⟩,⟨Z1140,Z4344,Z7662,Z1140⟩,⟨Z1936,(R (R Z5083 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u49 Z2577 49),Z5599,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z309,Z3761,Z6616,Z309⟩,⟨Z1329,Z4507,Z1329,Z1329⟩,⟨Z2133,Z5256,Z2133,Z2133⟩,⟨Z2804,(R Z5748 u56 56),Z2804,Z2804⟩⟩,⟨⟨(R u12 Z518 12),(R Z3997 u72 72),Z6816,(R u12 Z518 12)⟩,⟨(R u93 Z1485 93),Z4668,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R (R (R Z5382 u20 20) u84 84) u103 103),Z2269,Z2269⟩,⟨(R u124 Z2988 124),Z5998,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4198,Z7145,(R u80 Z819 80)⟩,⟨(R u80 Z1640 80),(R (R Z4805 u72 72) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2421 109),(R Z5483 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,Z6198,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3550,Z6500,(R u12 Z152 12)⟩,⟨Z1180,Z4374,Z7735,Z1180⟩,⟨Z1966,(R Z5123 u56 56),Z1966,Z1966⟩,⟨(R u113 Z2615 113),Z5641,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z359,Z3811,Z6660,Z359⟩,⟨Z1359,(R Z4540 u56 56),Z1359,Z1359⟩,⟨Z2178,Z5297,Z2178,Z2178⟩,⟨(R Z2839 u103 103),Z5809,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4030 u72 72),Z6846,(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),Z4704,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R Z5406 u20 20) u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3030 124),Z6030,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4239 u56 56),Z7273,(R Z905 u20 20)⟩,⟨Z1730,(R Z4831 u72 72),Z1730,Z1730⟩,⟨(R u80 Z2479 80),Z5510,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6262,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,Z6376,(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R (R Z4280 u20 20) u84 84),Z7493,(R Z985 u84 84)⟩,⟨(R u36 Z1821 36),(R Z4874 u72 72),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2517 113),Z5540,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z259,Z3645,Z6554,Z259⟩,⟨(R (R Z1226 u20 20) u56 56),Z4434,Z7798,(R (R Z1226 u20 20) u56 56)⟩,⟨Z2003,(R Z5189 u56 56),Z2003,Z2003⟩,⟨Z2751,(R Z5686 u103 103),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z6731,(R u65 Z447 65)⟩,⟨Z1404,Z4614,Z1404,Z1404⟩,⟨Z2212,(R (R (R Z5336 u20 20) u56 56) u84 84),Z2212,Z2212⟩,⟨(R u128 Z2886 128),(R Z5853 u56 56),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4139,Z6879,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R Z4766 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),(R Z5435 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6096,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z6420,(R u65 Z68 65)⟩,⟨Z1111,Z4316,Z7613,Z1111⟩,⟨(R u36 Z1837 36),Z5064,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2550 113),Z5575,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3718,Z6588,(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z4470,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5218 u56 56),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2779,(R (R Z5728 u56 56) u103 103),Z2779,Z2779⟩⟩,⟨⟨Z504,(R Z3982 u72 72),Z6768,Z504⟩,⟨(R u124 Z1452 124),(R Z4648 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2240,(R (R Z5358 u20 20) u84 84),Z2240,Z2240⟩,⟨(R Z2970 u60 60),Z5974,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4175 u56 56),Z7017,(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z4791 u20 20) u72 72) u84 84) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2384 45),(R Z5460 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3181 u64 64),Z6144,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,Z6466,(R u65 Z117 65)⟩,⟨Z1145,Z4351,Z7668,Z1145⟩,⟨Z1945,Z5089,Z1945,Z1945⟩,⟨(R u49 Z2587 49),(R Z5617 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z323,Z3765,Z6624,Z323⟩,⟨Z1342,(R Z4521 u103 103),Z1342,Z1342⟩,⟨Z2151,(R Z5277 u103 103),Z2151,Z2151⟩,⟨(R Z2809 u56 56),(R Z5791 u103 103),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z531,(R Z4003 u72 72),Z6827,Z531⟩,⟨(R u93 Z1489 93),Z4672,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5389 u20 20) u84 84),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2997,Z6003,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4207,Z7180,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z4813 u72 72),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R Z2457 u16 16),Z5489,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3294 128),Z6208,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3572,Z6508,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1190,Z4388,Z7743,Z1190⟩,⟨Z1971,(R Z5140 u103 103),Z1971,Z1971⟩,⟨Z2628,(R Z5649 u56 56),Z2628,Z2628⟩⟩,⟨⟨Z366,Z3823,Z6668,Z366⟩,⟨Z1370,Z4549,Z1370,Z1370⟩,⟨Z2183,(R (R Z5313 u20 20) u84 84),Z2183,Z2183⟩,⟨Z2870,Z5816,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4034 u56 56) u72 72),Z6851,(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),(R Z4714 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R (R Z5411 u20 20) u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3034 124),Z6048,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z926,Z4251,Z7312,Z926⟩,⟨(R Z1759 u100 100),(R Z4838 u72 72),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2496 49),(R Z5517 u56 56),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z6272,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6286,(R u65 Z20 65)⟩,⟨(R Z933 u84 84),(R (R Z4260 u20 20) u84 84),Z7345,(R Z933 u84 84)⟩,⟨Z1765,(R Z4847 u72 72),Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z5524 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z218,Z3613,Z6534,Z218⟩,⟨Z1198,Z4402,Z7759,Z1198⟩,⟨Z1976,(R Z5161 u56 56),Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z5658,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3847,Z6690,(R Z377 u16 16)⟩,⟨Z1384,Z4593,Z1384,Z1384⟩,⟨Z2188,(R (R (R Z5319 u20 20) u84 84) u103 103),Z2188,Z2188⟩,⟨(R u128 Z2875 128),(R (R Z5824 u56 56) u103 103),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4046 u72 72),Z6858,(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),(R Z4719 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z5419,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6066,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,Z6386,(R u1 Z40 1)⟩,⟨Z1065,(R (R Z4296 u20 20) u84 84),Z7531,Z1065⟩,⟨(R u36 Z1826 36),(R (R Z4881 u72 72) u103 103),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2523 49),(R Z5555 u56 56),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3672,Z6564,Z267⟩,⟨Z1242,Z4446,Z7806,Z1242⟩,⟨(R u36 Z2037 36),(R (R Z5196 u20 20) u84 84),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2764,(R Z5704 u56 56),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z463 12),Z3879,Z6741,(R u12 Z463 12)⟩,⟨Z1410,(R Z4623 u103 103),Z1410,Z1410⟩,⟨Z2223,(R (R Z5343 u20 20) u84 84),Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z5868,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4148,Z6951,Z671⟩,⟨(R u29 Z1565 29),(R Z4773 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z5443,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6120,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,Z6432,(R u1 Z89 1)⟩,⟨Z1127,Z4328,Z7635,Z1127⟩,⟨(R u45 Z1873 45),(R (R Z5074 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z5586,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3735,Z6602,Z300⟩,⟨Z1304,Z4486,Z1304,Z1304⟩,⟨(R u45 Z2096 45),(R Z5231 u56 56),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2784,Z5737,Z2784,Z2784⟩⟩,⟨⟨(R Z509 u76 76),(R Z3990 u72 72),Z6777,(R Z509 u76 76)⟩,⟨(R u29 Z1472 29),Z4656,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u36 Z2247 36),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z2978,Z5984,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z757 80),Z4186,Z7091,(R u80 Z757 80)⟩,⟨Z1617,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1617,Z1617⟩,⟨(R u45 Z2395 45),Z5475,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z6164,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z6476,(R u65 Z128 65)⟩,⟨Z1155,Z4362,Z7705,Z1155⟩,⟨Z1953,Z5106,Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z5624,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3774,Z6638,(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,Z4530,Z1350,Z1350⟩,⟨Z2158,Z5284,Z2158,Z2158⟩,⟨Z2828,Z5797,Z2828,Z2828⟩⟩,⟨⟨Z556,(R (R Z4018 u72 72) u103 103),Z6833,Z556⟩,⟨(R u93 Z1494 93),Z4690,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5396 u20 20) u84 84) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3017,Z6012,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4224 u103 103),Z7230,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2469 128),Z5497,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3299 128),Z6222,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z6356,(R u65 Z24 65)⟩,⟨(R Z960 u20 20),(R (R Z4266 u20 20) u84 84),Z7360,(R Z960 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z4852 u72 72),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2510 113),Z5531,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,Z6541,(R u65 Z233 65)⟩,⟨Z1203,Z4414,Z7770,Z1203⟩,⟨Z1989,(R Z5170 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z5673,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,Z6704,(R u1 Z414 1)⟩,⟨Z1391,Z4602,Z1391,Z1391⟩,⟨Z2199,(R (R Z5325 u20 20) u84 84),Z2199,Z2199⟩,⟨Z2879,(R (R Z5833 u56 56) u103 103),Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4125 u20 20) u84 84),Z6865,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z4752 u20 20) u72 72) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z5424,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6076,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3401,Z6404,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R Z4306 u20 20) u84 84),Z7543,(R u93 Z1082 93)⟩,⟨(R u36 Z1830 36),(R Z4888 u72 72),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2527 49),(R Z5564 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3680,Z6574,Z281⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4454 u56 56),Z7824,(R (R Z1252 u72 72) u84 84)⟩,⟨Z2045,(R (R Z5203 u20 20) u84 84),Z2045,Z2045⟩,⟨Z2772,Z5719,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z475 12),Z3883,Z6752,(R u12 Z475 12)⟩,⟨Z1414,(R (R Z4634 u56 56) u103 103),Z1414,Z1414⟩,⟨Z2232,(R (R (R Z5348 u20 20) u56 56) u84 84),Z2232,Z2232⟩,⟨Z2946,Z5956,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),(R Z4159 u103 103),Z6974,(R u80 Z708 80)⟩,⟨(R u29 Z1569 29),(R Z4783 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),(R Z5450 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6130,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,Z6452,(R u1 Z100 1)⟩,⟨Z1136,(R Z4338 u103 103),Z7652,Z1136⟩,⟨(R u109 Z1917 109),(R (R Z5079 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2574,(R Z5594 u56 56),Z2574,Z2574⟩⟩,⟨⟨Z306,Z3758,Z6610,Z306⟩,⟨Z1323,(R Z4498 u56 56),Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5246,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2801,Z5742,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z515 12),(R Z3994 u72 72),Z6804,(R u12 Z515 12)⟩,⟨(R u29 Z1476 29),(R Z4660 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2255 12),(R (R (R Z5369 u20 20) u56 56) u84 84),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z2985 124),Z5992,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4191 u20 20) u84 84),Z7111,(R u80 Z806 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z4801 u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z5480,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),Z6192,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z6488,Z141⟩,⟨Z1172,Z4369,Z7725,Z1172⟩,⟨Z1961,Z5114,Z1961,Z1961⟩,⟨(R u113 Z2612 113),(R Z5634 u56 56),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z3797,Z6654,Z354⟩,⟨Z1356,Z4536,Z1356,Z1356⟩,⟨Z2172,Z5293,Z2172,Z2172⟩,⟨(R Z2836 u103 103),(R Z5803 u56 56),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4023 u72 72),Z6841,(R Z560 u76 76)⟩,⟨(R u93 Z1498 93),(R Z4696 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),(R (R Z5401 u20 20) u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3024 u60 60),Z6020,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4235,Z7263,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z4826 u72 72),Z1712,Z1712⟩,⟨(R u80 Z2476 80),(R Z5505 u56 56),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6253,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3363,Z6366,(R u65 Z28 65)⟩,⟨Z981,(R (R Z4271 u20 20) u84 84),Z7381,Z981⟩,⟨(R Z1817 u103 103),(R (R Z4868 u72 72) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),Z5536,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z3635,Z6548,Z255⟩,⟨(R (R Z1223 u20 20) u56 56),Z4426,Z7780,(R (R Z1223 u20 20) u56 56)⟩,⟨Z1999,Z5176,Z1999,Z1999⟩,⟨Z2734,Z5679,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z6723,(R u65 Z440 65)⟩,⟨Z1401,(R Z4606 u56 56),Z1401,Z1401⟩,⟨Z2209,(R (R Z5329 u20 20) u84 84),Z2209,Z2209⟩,⟨(R u128 Z2883 128),(R Z5848 u56 56),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4132,Z6872,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z4760 u72 72) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z5430,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3088 124),Z6084,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z6414,(R u65 Z65 65)⟩,⟨Z1101,Z4313,Z7570,Z1101⟩,⟨(R u36 Z1834 36),(R (R Z4900 u56 56) u72 72),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2531 49),Z5570,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z3708,Z6582,Z291⟩,⟨(R u29 Z1260 29),Z4463,Z7835,(R u29 Z1260 29)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5208,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2776,Z5724,Z2776,Z2776⟩⟩,⟨⟨Z495,(R Z3978 u72 72),Z6758,Z495⟩,⟨Z1440,(R Z4644 u103 103),Z1440,Z1440⟩,⟨Z2237,(R (R Z5354 u20 20) u84 84),Z2237,Z2237⟩,⟨Z2964,Z5964,Z2964,Z2964⟩⟩,⟨⟨Z722,Z4167,Z6996,Z722⟩,⟨(R u93 Z1583 93),(R (R (R Z4787 u20 20) u72 72) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),(R Z5456 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6138,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z6460,(R u1 Z104 1)⟩,⟨Z1142,Z4346,Z7663,Z1142⟩,⟨Z1937,(R (R (R Z5084 u20 20) u56 56) u84 84),Z1937,Z1937⟩,⟨(R u49 Z2578 49),(R Z5600 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z310,Z3762,Z6618,Z310⟩,⟨Z1330,Z4510,Z1330,Z1330⟩,⟨Z2136,Z5257,Z2136,Z2136⟩,⟨Z2805,(R Z5749 u56 56),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z519 12),(R Z3998 u72 72),Z6818,(R u12 Z519 12)⟩,⟨(R u93 Z1486 93),Z4669,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2271 124),(R (R Z5385 u20 20) u84 84),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2989,Z6000,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4202,Z7153,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z4809 u56 56) u72 72),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2424 109),(R (R Z5484 u56 56) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6200,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3559,Z6502,(R u36 (R u12 Z156 12) 36)⟩,⟨Z1181,Z4377,Z7739,Z1181⟩,⟨Z1967,(R Z5134 u56 56),Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z5642,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3813,Z6662,Z360⟩,⟨Z1360,Z4546,Z1360,Z1360⟩,⟨Z2179,(R Z5308 u56 56),Z2179,Z2179⟩,⟨Z2867,Z5810,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z567 12),(R Z4031 u72 72),Z6848,(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z4706,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),(R (R Z5407 u20 20) u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3031 124),Z6034,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4246,Z7276,(R Z906 u20 20)⟩,⟨Z1737,(R (R Z4834 u56 56) u72 72),Z1737,Z1737⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5512,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6266,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3384,Z6378,(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4282 u20 20) u84 84) u103 103),Z7504,(R Z986 u84 84)⟩,⟨(R u36 Z1822 36),(R Z4875 u72 72),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2518 113),Z5541,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z260,Z3647,Z6556,Z260⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4437 u103 103),Z7799,(R (R Z1227 u20 20) u56 56)⟩,⟨Z2030,Z5192,Z2030,Z2030⟩,⟨Z2752,Z5692,Z2752,Z2752⟩⟩,⟨⟨Z455,Z3875,Z6732,Z455⟩,⟨Z1406,Z4616,Z1406,Z1406⟩,⟨Z2217,(R (R Z5338 u20 20) u84 84),Z2217,Z2217⟩,⟨Z2889,Z5855,Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4142,Z6889,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z4767 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5436,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3092 124),Z6102,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,Z6424,(R u65 Z69 65)⟩,⟨Z1114,Z4318,Z7616,Z1114⟩,⟨(R u36 Z1838 36),(R Z5069 u56 56),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2551 113),Z5576,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,Z6592,(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z4471,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5222,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2780,(R Z5730 u103 103),Z2780,Z2780⟩⟩,⟨⟨Z505,(R Z3983 u72 72),Z6771,Z505⟩,⟨(R (R Z1460 u76 76) u84 84),Z4650,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2241,(R (R (R Z5359 u20 20) u56 56) u84 84),Z2241,Z2241⟩,⟨Z2971,Z5976,Z2971,Z2971⟩⟩,⟨⟨(R Z747 u16 16),(R Z4176 u56 56),Z7020,(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R (R (R Z4792 u20 20) u72 72) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z5462,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),Z6146,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z6468,(R u65 Z118 65)⟩,⟨Z1146,Z4352,Z7689,Z1146⟩,⟨Z1946,Z5091,Z1946,Z1946⟩,⟨(R u49 Z2588 49),Z5618,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3767,Z6630,Z340⟩,⟨Z1343,(R Z4522 u103 103),Z1343,Z1343⟩,⟨Z2152,Z5278,Z2152,Z2152⟩,⟨(R Z2810 u56 56),(R (R Z5792 u56 56) u103 103),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z550,(R Z4007 u72 72),Z6829,Z550⟩,⟨(R u93 Z1490 93),(R Z4679 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z6004,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4211,Z7181,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4814 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5490 u56 56),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6210,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3575,Z6512,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1193,(R Z4390 u103 103),Z7748,Z1193⟩,⟨Z1972,Z5141,Z1972,Z1972⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5652,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z369,Z3830,Z6674,Z369⟩,⟨Z1380,Z4550,Z1380,Z1380⟩,⟨Z2184,(R (R Z5314 u20 20) u84 84),Z2184,Z2184⟩,⟨(R u128 Z2871 128),(R (R Z5819 u56 56) u103 103),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4035 u56 56) u72 72),Z6853,(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R Z4715 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5413 u20 20) u56 56) u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3035 124),Z6050,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z927,(R (R Z4254 u20 20) u84 84),Z7332,Z927⟩,⟨(R Z1760 u100 100),(R Z4840 u72 72),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2497 49),Z5519,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,Z6274,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35504 ok35504)
